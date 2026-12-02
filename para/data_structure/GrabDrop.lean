/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import para.data_structure.Tape

/-!
# The grab-drop category

`GB C` is the grab-drop category $\mathrm{GB}(\mathcal{C})$ of *Models are Morphisms*,
the paper, Definition "Grab/Drop Category". A morphism is a
`GBTriplet`, the paper's $\langle P_\alpha, f, Q_\beta \rangle$, taken up to
`GBTriplet.NamedRel`, the relation that rearranges each tape by a `Tape.Reindexing` and
keeps the name of every slot. the diagram library's counterpart is `para/data_structure/Para.py`, whose
`Grab` and `Drop` are the tape seeds, and `para/data_structure/ParaWrap.py`, whose
`ParaWrap` is the triplet.

`para/algebra/GrabDropMonoidal.lean` adds the products and the decomposition of a triplet
into its seeds.
-/

universe v u

namespace LeanNCD

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism $\langle P_\alpha, f, Q_\beta \rangle : X \to Y$ of the grab-drop category
before the quotient, from the paper, Definition "Grab/Drop
Category", item "Morphisms (the tape)". `grab` is the grab tape $P_\alpha$, `drop` is the
drop tape $Q_\beta$, and `underlying` is the underlying morphism
$f : P \otimes X \to Y \otimes Q$ of `C`. the diagram library's counterpart is `ParaWrap` of
`para/data_structure/ParaWrap.py`, whose `body` is the underlying morphism and whose
`grabs` and `drops` name a slot against each operand and result that is taped. -/
structure GBTriplet (X Y : C) where
  grab : Tape C
  drop : Tape C
  underlying : grab.obj ⊗ X ⟶ Y ⊗ drop.obj

namespace GBTriplet

/-- The triplet $\langle 1, \lambda_X ; \rho_X^{-1}, 1 \rangle : X \to X$, the identity. -/
def id (X : C) : GBTriplet X X where
  grab := .unit
  drop := .unit
  underlying := (λ_ X).hom ≫ (ρ_ X).inv

/-- The composite of the paper's item "Composition",
$\langle P_\alpha, f, Q_\beta \rangle ; \langle R_\gamma, g, S_\delta \rangle =
\langle R_\gamma \otimes P_\alpha, (\mathrm{id}_R \otimes f) ; (g \otimes \mathrm{id}_Q),
S_\delta \otimes Q_\beta \rangle$, with the associators of `C` written out. -/
def comp {X Y Z : C} (t : GBTriplet X Y) (s : GBTriplet Y Z) : GBTriplet X Z where
  grab := s.grab.tensor t.grab
  drop := s.drop.tensor t.drop
  underlying := (α_ _ _ _).hom ≫ s.grab.obj ◁ t.underlying ≫ (α_ _ _ _).inv ≫
    s.underlying ▷ t.drop.obj ≫ (α_ _ _ _).hom

/-- `t'` is `t` with its grab tape changed along `σ` and its drop tape along `τ`:
$f = (\sigma \otimes X) ; f' ; (Y \otimes \tau^{-1})$. The relation `Reparam` is the
reparametrisation of $\mathbf{Para}$. -/
def Reparam {X Y : C} (t t' : GBTriplet X Y) (σ : t.grab.obj ≅ t'.grab.obj)
    (τ : t.drop.obj ≅ t'.drop.obj) : Prop :=
  t.underlying = σ.hom ▷ X ≫ t'.underlying ≫ Y ◁ τ.inv

namespace Reparam

variable {X Y : C}

lemma refl (t : GBTriplet X Y) : Reparam t t (Iso.refl _) (Iso.refl _) := by
  simp [Reparam]

lemma symm {t t' : GBTriplet X Y} {σ τ} (h : Reparam t t' σ τ) :
    Reparam t' t σ.symm τ.symm := by
  simp only [Reparam] at h ⊢
  simp [h]

lemma trans {t t' t'' : GBTriplet X Y} {σ τ σ' τ'} (h : Reparam t t' σ τ)
    (h' : Reparam t' t'' σ' τ') : Reparam t t'' (σ ≪≫ σ') (τ ≪≫ τ') := by
  simp only [Reparam] at h h' ⊢
  simp [h, h']

private lemma comp_left_aux {Z P P' Q Q' R S : C} (σ : P ≅ P') (τ : Q ≅ Q')
    (f' : P' ⊗ X ⟶ Y ⊗ Q') (g : R ⊗ Y ⟶ Z ⊗ S) :
    (α_ _ _ _).hom ≫ R ◁ (σ.hom ▷ X ≫ f' ≫ Y ◁ τ.inv) ≫ (α_ _ _ _).inv ≫
      g ▷ Q ≫ (α_ _ _ _).hom =
    ((R ◁ σ.hom) ▷ X) ≫ ((α_ _ _ _).hom ≫ R ◁ f' ≫ (α_ _ _ _).inv ≫
      g ▷ Q' ≫ (α_ _ _ _).hom) ≫ Z ◁ (S ◁ τ.inv) := by
  have h : (R ⊗ Y) ◁ τ.inv ≫ g ▷ Q = g ▷ Q' ≫ (Z ⊗ S) ◁ τ.inv := whisker_exchange _ _
  calc _ = (α_ _ _ _).hom ≫ R ◁ (σ.hom ▷ X ≫ f') ≫ (α_ _ _ _).inv ≫
      ((R ⊗ Y) ◁ τ.inv ≫ g ▷ Q) ≫ (α_ _ _ _).hom := by monoidal
    _ = _ := by rw [h]; monoidal

private lemma comp_right_aux {Z P Q R R' S S' : C} (σ : R ≅ R') (τ : S ≅ S')
    (f : P ⊗ X ⟶ Y ⊗ Q) (g' : R' ⊗ Y ⟶ Z ⊗ S') :
    (α_ _ _ _).hom ≫ R ◁ f ≫ (α_ _ _ _).inv ≫ (σ.hom ▷ Y ≫ g' ≫ Z ◁ τ.inv) ▷ Q ≫
      (α_ _ _ _).hom =
    ((σ.hom ▷ P) ▷ X) ≫ ((α_ _ _ _).hom ≫ R' ◁ f ≫ (α_ _ _ _).inv ≫
      g' ▷ Q ≫ (α_ _ _ _).hom) ≫ Z ◁ (τ.inv ▷ Q) := by
  have h : R ◁ f ≫ σ.hom ▷ (Y ⊗ Q) = σ.hom ▷ (P ⊗ X) ≫ R' ◁ f := whisker_exchange _ _
  calc _ = (α_ _ _ _).hom ≫ (R ◁ f ≫ σ.hom ▷ (Y ⊗ Q)) ≫ (α_ _ _ _).inv ≫
      (g' ≫ Z ◁ τ.inv) ▷ Q ≫ (α_ _ _ _).hom := by monoidal
    _ = _ := by rw [h]; monoidal

lemma comp_left {Z : C} {t t' : GBTriplet X Y} {σ τ} (h : Reparam t t' σ τ)
    (s : GBTriplet Y Z) :
    Reparam (t.comp s) (t'.comp s) (Iso.refl _ ⊗ᵢ σ) (Iso.refl _ ⊗ᵢ τ) := by
  simp only [Reparam] at h
  simp only [Reparam, comp, tensorIso_hom, tensorIso_inv, Iso.refl_hom, Iso.refl_inv,
    id_tensorHom, h]
  exact comp_left_aux σ τ t'.underlying s.underlying

lemma comp_right {Z : C} (t : GBTriplet X Y) {s s' : GBTriplet Y Z} {σ τ}
    (h : Reparam s s' σ τ) :
    Reparam (t.comp s) (t.comp s') (σ ⊗ᵢ Iso.refl _) (τ ⊗ᵢ Iso.refl _) := by
  simp only [Reparam] at h
  simp only [Reparam, comp, tensorIso_hom, tensorIso_inv, Iso.refl_hom, Iso.refl_inv,
    tensorHom_id, h]
  exact comp_right_aux σ τ t.underlying s'.underlying

end Reparam

/-- Two triplets are related when one is the other with each tape reparametrised by an
isomorphism of `C`. `IsoRel` is the relation of $\mathbf{Para}$, which ignores the names
of the slots. -/
def IsoRel {X Y : C} (t t' : GBTriplet X Y) : Prop :=
  ∃ σ τ, Reparam t t' σ τ

variable [BraidedCategory C]

/-- Two triplets are related when one is the other with each tape rearranged by a
`Tape.Reindexing`, which keeps the name of every slot. `NamedRel` is the reading of the
paper's "considered equivalent if their graphs are equal up to tape names" in which a free
name is kept, as `recommendations/8NamedSlots.tex` asks. -/
def NamedRel {X Y : C} (t t' : GBTriplet X Y) : Prop :=
  ∃ (σ : Tape.Reindexing t.grab t'.grab) (τ : Tape.Reindexing t.drop t'.drop),
    Reparam t t' σ.iso τ.iso

namespace NamedRel

variable {X Y : C}

lemma toIsoRel {t t' : GBTriplet X Y} (h : NamedRel t t') : IsoRel t t' :=
  let ⟨σ, τ, e⟩ := h
  ⟨σ.iso, τ.iso, e⟩

lemma refl (t : GBTriplet X Y) : NamedRel t t :=
  ⟨.refl _, .refl _, Reparam.refl t⟩

lemma symm {t t' : GBTriplet X Y} (h : NamedRel t t') : NamedRel t' t :=
  let ⟨σ, τ, e⟩ := h
  ⟨σ.symm, τ.symm, e.symm⟩

lemma trans {t t' t'' : GBTriplet X Y} (h : NamedRel t t') (h' : NamedRel t' t'') :
    NamedRel t t'' :=
  let ⟨σ, τ, e⟩ := h
  let ⟨σ', τ', e'⟩ := h'
  ⟨σ.trans σ', τ.trans τ', e.trans e'⟩

lemma equivalence : Equivalence (@NamedRel C _ _ _ X Y) :=
  ⟨refl, symm, trans⟩

lemma comp {Z : C} {t t' : GBTriplet X Y} {s s' : GBTriplet Y Z} (h : NamedRel t t')
    (h' : NamedRel s s') : NamedRel (t.comp s) (t'.comp s') :=
  let ⟨σ, τ, e⟩ := h
  let ⟨σ', τ', e'⟩ := h'
  trans (t' := t'.comp s)
    ⟨(Tape.Reindexing.refl _).tensor σ, (Tape.Reindexing.refl _).tensor τ, e.comp_left s⟩
    ⟨σ'.tensor (.refl _), τ'.tensor (.refl _), e'.comp_right t'⟩

lemma id_comp {Z : C} (s : GBTriplet Y Z) : NamedRel ((id Y).comp s) s :=
  ⟨.rightUnitor _, .rightUnitor _, by
    dsimp only [Reparam, GBTriplet.comp, id, Tape.Reindexing.iso, Tape.obj]
    monoidal⟩

lemma comp_id (t : GBTriplet X Y) : NamedRel (t.comp (id Y)) t :=
  ⟨.leftUnitor _, .leftUnitor _, by
    dsimp only [Reparam, GBTriplet.comp, id, Tape.Reindexing.iso, Tape.obj]
    monoidal⟩

lemma assoc {Z W : C} (t : GBTriplet X Y) (s : GBTriplet Y Z) (r : GBTriplet Z W) :
    NamedRel ((t.comp s).comp r) (t.comp (s.comp r)) :=
  ⟨(Tape.Reindexing.associator _ _ _).symm, (Tape.Reindexing.associator _ _ _).symm, by
    dsimp only [Reparam, GBTriplet.comp, Tape.Reindexing.iso, Tape.obj, Iso.symm_hom,
      Iso.symm_inv]
    monoidal⟩

end NamedRel

/-- The triplets from `X` to `Y` with the relation `NamedRel`. -/
instance setoid (X Y : C) : Setoid (GBTriplet X Y) :=
  ⟨NamedRel, NamedRel.equivalence⟩

end GBTriplet

/-- The grab-drop category $\mathrm{GB}(\mathcal{C})$ of the paper,
Definition "Grab/Drop Category". Its objects are those of `C`, and a morphism is a
`GBTriplet` up to `GBTriplet.NamedRel`. the diagram library builds the same morphisms as `Para`
expressions over `Grab` and `Drop`, in `para/data_structure/Para.py`. -/
structure GB (C : Type u) : Type u where
  /-- The object of `GB C` that an object of `C` stands for. -/
  of ::
  /-- The object of `C` that an object of `GB C` stands for. -/
  as : C

namespace GB

omit [Category.{v} C] [MonoidalCategory C] in
@[simp] lemma as_of (X : C) : (of X).as = X := rfl

variable [BraidedCategory C]

instance category : Category.{max u v} (GB C) where
  Hom X Y := Quotient (GBTriplet.setoid X.as Y.as)
  id X := ⟦GBTriplet.id X.as⟧
  comp := Quotient.map₂ GBTriplet.comp (fun _ _ h _ _ h' => GBTriplet.NamedRel.comp h h')
  id_comp := by
    rintro X Y ⟨s⟩
    exact Quotient.sound (GBTriplet.NamedRel.id_comp s)
  comp_id := by
    rintro X Y ⟨t⟩
    exact Quotient.sound (GBTriplet.NamedRel.comp_id t)
  assoc := by
    rintro X Y Z W ⟨t⟩ ⟨s⟩ ⟨r⟩
    exact Quotient.sound (GBTriplet.NamedRel.assoc t s r)

/-- The morphism of `GB C` that a triplet stands for. -/
def mk {X Y : C} (t : GBTriplet X Y) : of X ⟶ of Y := ⟦t⟧

lemma mk_surjective {X Y : GB C} (f : X ⟶ Y) : ∃ t : GBTriplet X.as Y.as, mk t = f :=
  Quotient.exists_rep f

lemma exists_mk {X Y : C} (f : of X ⟶ of Y) : ∃ t : GBTriplet X Y, mk t = f :=
  Quotient.exists_rep f

@[simp] lemma mk_comp {X Y Z : C} (t : GBTriplet X Y) (s : GBTriplet Y Z) :
    mk t ≫ mk s = mk (t.comp s) := rfl

@[simp] lemma id_eq (X : C) : 𝟙 (of X) = mk (GBTriplet.id X) := rfl

lemma mk_eq_mk {X Y : C} {t t' : GBTriplet X Y} :
    mk t = mk t' ↔ GBTriplet.NamedRel t t' :=
  Quotient.eq

/-- Two triplets give one morphism when a reindexing of each tape relates them. -/
lemma mk_eq_of_reindexing {X Y : C} {t t' : GBTriplet X Y}
    (σ : Tape.Reindexing t.grab t'.grab) (τ : Tape.Reindexing t.drop t'.drop)
    (h : t.underlying = σ.iso.hom ▷ X ≫ t'.underlying ≫ Y ◁ τ.iso.inv) : mk t = mk t' :=
  mk_eq_mk.2 ⟨σ, τ, h⟩

/-- The tape-free triplet $\langle 1, f, 1 \rangle$, a base seed of the paper's item
"Morphisms (seeds)", with the unitors of `C` written out. -/
def baseTriplet {X Y : C} (f : X ⟶ Y) : GBTriplet X Y where
  grab := .unit
  drop := .unit
  underlying := (λ_ X).hom ≫ f ≫ (ρ_ Y).inv

/-- The identity-on-objects functor $\mathcal{C} \to \mathrm{GB}(\mathcal{C})$ that sends a
morphism to its tape-free triplet $\langle 1, f, 1 \rangle$. the diagram library uses a morphism of the
base category inside a `Para` expression unchanged. -/
abbrev base : C ⥤ GB C where
  obj := of
  map f := mk (baseTriplet f)
  map_id X := by simp [baseTriplet, GBTriplet.id]
  map_comp f g := by
    symm
    refine mk_eq_of_reindexing (.leftUnitor _) (.leftUnitor _) ?_
    dsimp only [GBTriplet.comp, baseTriplet, Tape.Reindexing.iso, Tape.obj]
    monoidal

omit [BraidedCategory C] in
@[simp] lemma baseTriplet_id (X : C) : baseTriplet (𝟙 X) = GBTriplet.id X := by
  simp [baseTriplet, GBTriplet.id]

@[simp] lemma base_obj (X : C) : base.obj X = of X := rfl
@[simp] lemma base_map {X Y : C} (f : X ⟶ Y) : base.map f = mk (baseTriplet f) := rfl

/-- The grab of a whole tape, $\langle A, \mathrm{id}_A, 1 \rangle : 1 \to A$. -/
def grabTape (A : Tape C) : of (𝟙_ C) ⟶ of A.obj :=
  mk ⟨A, .unit, 𝟙 _⟩

/-- The drop of a whole tape, $\langle 1, \mathrm{id}_A, A \rangle : A \to 1$. -/
def dropTape (A : Tape C) : of A.obj ⟶ of (𝟙_ C) :=
  mk ⟨.unit, A, 𝟙 _⟩

/-- The grab $\langle P_\alpha, \mathrm{id}_P, 1 \rangle : 1 \to P$ of the paper's item
"Morphisms (seeds)". the diagram library's counterpart is `Para.Grab(α, P)`. -/
def grab (α : UID) (P : C) : of (𝟙_ C) ⟶ of P :=
  grabTape (.slot α P)

/-- The drop $\langle 1, \mathrm{id}_P, P_\alpha \rangle : P \to 1$ of the paper's item
"Morphisms (seeds)". the diagram library's counterpart is `Para.Drop(α, P)`. -/
def drop (α : UID) (P : C) : of P ⟶ of (𝟙_ C) :=
  dropTape (.slot α P)

end GB

end LeanNCD
