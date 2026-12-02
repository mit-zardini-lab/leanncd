/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.GrabDrop

/-!
# Products in the grab-drop category

The item "Products" of *Models are Morphisms*, the paper, Definition
"Grab/Drop Category", places two triplets side by side and gathers their tapes with the
symmetry of `C`. This file states the product through whiskering, as Mathlib's
`MonoidalCategory` does, and proves it equal to the paper's formula. It gives `GB C` the
structure of a symmetric monoidal category when `C` is symmetric. It also proves the
decomposition of a triplet into its seeds,
$\langle P_\alpha, f, Q_\beta \rangle = (\mathrm{grab}_\alpha(P) \otimes \mathrm{id}_X) ; f ;
(\mathrm{id}_Y \otimes \mathrm{drop}_\beta(Q))$, which the diagram library writes as `ParaWrap.to_base` in
`para/data_structure/ParaWrap.py`.
-/

universe v u

namespace LeanNCD

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C]

namespace GBTriplet

/-- The triplet $\langle P, f, Q \rangle \otimes \mathrm{id}_Z : X \otimes Z \to Y \otimes Z$.
The braiding $Q \otimes Z \cong Z \otimes Q$ carries the drop tape past `Z`. -/
def whiskerRight {X Y : C} (t : GBTriplet X Y) (Z : C) : GBTriplet (X ⊗ Z) (Y ⊗ Z) where
  grab := t.grab
  drop := t.drop
  underlying := (α_ _ X Z).inv ≫ t.underlying ▷ Z ≫ (α_ Y _ Z).hom ≫
    Y ◁ (β_ t.drop.obj Z).hom ≫ (α_ Y Z _).inv

/-- The triplet $\mathrm{id}_Z \otimes \langle P, f, Q \rangle : Z \otimes X \to Z \otimes Y$.
The braiding $P \otimes Z \cong Z \otimes P$ carries the grab tape past `Z`. -/
def whiskerLeft (Z : C) {X Y : C} (t : GBTriplet X Y) : GBTriplet (Z ⊗ X) (Z ⊗ Y) where
  grab := t.grab
  drop := t.drop
  underlying := (α_ _ Z X).inv ≫ (β_ t.grab.obj Z).hom ▷ X ≫ (α_ Z _ X).hom ≫
    Z ◁ t.underlying ≫ (α_ Z Y _).inv

namespace Reparam

variable {X Y : C}

lemma whiskerRight {t t' : GBTriplet X Y} {σ τ} (h : Reparam t t' σ τ) (Z : C) :
    Reparam (t.whiskerRight Z) (t'.whiskerRight Z) σ τ := by
  simp only [Reparam] at h
  simp only [Reparam, GBTriplet.whiskerRight, h]
  calc _ = (α_ _ X Z).inv ≫ (σ.hom ▷ X ≫ t'.underlying) ▷ Z ≫ (α_ Y _ Z).hom ≫
        Y ◁ (τ.inv ▷ Z ≫ (β_ t.drop.obj Z).hom) ≫ (α_ Y Z _).inv := by monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left]; monoidal

lemma whiskerLeft {t t' : GBTriplet X Y} {σ τ} (h : Reparam t t' σ τ) (Z : C) :
    Reparam (t.whiskerLeft Z) (t'.whiskerLeft Z) σ τ := by
  simp only [Reparam] at h
  simp only [Reparam, GBTriplet.whiskerLeft, h]
  symm
  calc _ = (α_ _ Z X).inv ≫ (σ.hom ▷ Z ≫ (β_ t'.grab.obj Z).hom) ▷ X ≫ (α_ Z _ X).hom ≫
        Z ◁ t'.underlying ≫ (α_ Z Y _).inv ≫ (Z ⊗ Y) ◁ τ.inv := by monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left]; monoidal

end Reparam

namespace NamedRel

variable {X Y : C}

lemma whiskerRight {t t' : GBTriplet X Y} (h : NamedRel t t') (Z : C) :
    NamedRel (t.whiskerRight Z) (t'.whiskerRight Z) :=
  let ⟨σ, τ, e⟩ := h
  ⟨σ, τ, e.whiskerRight Z⟩

lemma whiskerLeft {t t' : GBTriplet X Y} (h : NamedRel t t') (Z : C) :
    NamedRel (t.whiskerLeft Z) (t'.whiskerLeft Z) :=
  let ⟨σ, τ, e⟩ := h
  ⟨σ, τ, e.whiskerLeft Z⟩

end NamedRel

/-- The product of the paper's item "Products",
$\langle P_\alpha, f, Q_\beta \rangle \otimes \langle R_\gamma, h, S_\delta \rangle =
\langle P_\alpha \otimes R_\gamma, \mathrm{rng}_{0,2,1,3} ; (f \otimes h) ; \mathrm{rng}_{0,2,1,3},
Q_\beta \otimes S_\delta \rangle$ of the paper. Mathlib's `tensorμ` is the
rearrangement $\mathrm{rng}_{0,2,1,3}$. -/
def tensor {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    GBTriplet (X ⊗ Z) (Y ⊗ W) where
  grab := t.grab.tensor s.grab
  drop := t.drop.tensor s.drop
  underlying := tensorμ _ _ _ _ ≫ (t.underlying ⊗ₘ s.underlying) ≫ tensorμ _ _ _ _

/-- The identity beside `s` followed by `t` beside the identity is the paper's product. -/
lemma NamedRel.whiskerLeft_comp_whiskerRight {X Y Z W : C} (t : GBTriplet X Y)
    (s : GBTriplet Z W) : NamedRel ((s.whiskerLeft X).comp (t.whiskerRight W)) (t.tensor s) := by
  obtain ⟨P, Q, f⟩ := t
  obtain ⟨R, S, g⟩ := s
  refine ⟨.refl _, .refl _, ?_⟩
  dsimp only [Reparam, GBTriplet.comp, GBTriplet.whiskerLeft, GBTriplet.whiskerRight,
    GBTriplet.tensor, Tape.Reindexing.iso,
    Tape.obj, Iso.refl_hom, Iso.refl_inv, tensorμ]
  rw [tensorHom_def']
  monoidal

end GBTriplet

namespace GB

/-- The morphism $f \otimes \mathrm{id}_Z$ of `GB C`, well defined on the quotient. -/
def whiskerRight {X Y : C} (f : of X ⟶ of Y) (Z : C) : of (X ⊗ Z) ⟶ of (Y ⊗ Z) :=
  Quotient.map (fun t => GBTriplet.whiskerRight t Z)
    (fun _ _ h => GBTriplet.NamedRel.whiskerRight h Z) f

/-- The morphism $\mathrm{id}_Z \otimes f$ of `GB C`, well defined on the quotient. -/
def whiskerLeft (Z : C) {X Y : C} (f : of X ⟶ of Y) : of (Z ⊗ X) ⟶ of (Z ⊗ Y) :=
  Quotient.map (fun t => GBTriplet.whiskerLeft Z t)
    (fun _ _ h => GBTriplet.NamedRel.whiskerLeft h Z) f

/-- The product $f \otimes g$ of the paper's item "Products", as $f$ beside the identity
followed by the identity beside $g$. Its grab tape is $R_\gamma \otimes P_\alpha$, the
reverse of the paper's $P_\alpha \otimes R_\gamma$. `GB.tensorHom_mk` proves it equal to the
paper's triplet `GBTriplet.tensor` when `C` is symmetric. -/
def tensorHom {X Y Z W : C} (f : of X ⟶ of Y) (g : of Z ⟶ of W) :
    of (X ⊗ Z) ⟶ of (Y ⊗ W) :=
  whiskerRight f Z ≫ whiskerLeft Y g

@[simp] lemma whiskerRight_mk {X Y : C} (t : GBTriplet X Y) (Z : C) :
    GB.whiskerRight (mk t) Z = mk (t.whiskerRight Z) := rfl

@[simp] lemma whiskerLeft_mk (Z : C) {X Y : C} (t : GBTriplet X Y) :
    GB.whiskerLeft Z (mk t) = mk (t.whiskerLeft Z) := rfl

lemma tensorHom_mk_eq_comp {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    GB.tensorHom (mk t) (mk s) = mk ((t.whiskerRight Z).comp (s.whiskerLeft Y)) := rfl

lemma whiskerRight_base {X Y : C} (f : X ⟶ Y) (Z : C) :
    GB.whiskerRight (base.map f) Z = base.map (f ▷ Z) := by
  rw [base_map, base_map, whiskerRight_mk]
  refine mk_eq_of_reindexing (.refl _) (.refl _) ?_
  dsimp only [GBTriplet.whiskerRight, baseTriplet, Tape.Reindexing.iso, Tape.obj]
  rw [braiding_tensorUnit_left]
  monoidal

lemma whiskerLeft_base (Z : C) {X Y : C} (f : X ⟶ Y) :
    GB.whiskerLeft Z (base.map f) = base.map (Z ◁ f) := by
  rw [base_map, base_map, whiskerLeft_mk]
  refine mk_eq_of_reindexing (.refl _) (.refl _) ?_
  dsimp only [GBTriplet.whiskerLeft, baseTriplet, Tape.Reindexing.iso, Tape.obj]
  rw [braiding_tensorUnit_left]
  monoidal

lemma tensorHom_base {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    GB.tensorHom (base.map f) (base.map g) = base.map (f ⊗ₘ g) := by
  change GB.whiskerRight _ _ ≫ GB.whiskerLeft _ _ = _
  rw [whiskerRight_base, whiskerLeft_base, ← base.map_comp, tensorHom_def]

/-- The decomposition of the paper's closing paragraph: a triplet is its grab tape beside
the identity, then its underlying morphism as a tape-free seed, then the identity beside
its drop tape, up to the unitors of `C`. the diagram library's `ParaWrap.to_base` writes a wrap out the
same way. -/
theorem mk_eq_seeds {X Y : C} (t : GBTriplet X Y) :
    mk t = base.map (λ_ X).inv ≫ GB.whiskerRight (grabTape t.grab) X ≫
      base.map t.underlying ≫ GB.whiskerLeft Y (dropTape t.drop) ≫ base.map (ρ_ Y).hom := by
  simp only [grabTape, dropTape, whiskerRight_mk, whiskerLeft_mk]
  symm
  refine mk_eq_of_reindexing
    ((Tape.Reindexing.rightUnitor _).trans
      ((((Tape.Reindexing.rightUnitor _).trans (.rightUnitor _)).tensor (.refl _)).trans
        (.leftUnitor _)))
    ((Tape.Reindexing.rightUnitor _).trans ((Tape.Reindexing.rightUnitor _).trans
      ((Tape.Reindexing.rightUnitor _).trans (.leftUnitor _)))) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, GBTriplet.whiskerLeft, baseTriplet,
    Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv, tensorIso_hom,
    Iso.refl_hom]
  rw [braiding_tensorUnit_left, braiding_tensorUnit_left]
  monoidal

/-- The decomposition for a triplet with one slot on each tape,
$\langle P_\alpha, f, Q_\beta \rangle = (\mathrm{grab}_\alpha(P) \otimes \mathrm{id}_X) ; f ;
(\mathrm{id}_Y \otimes \mathrm{drop}_\beta(Q))$, the paper's
`((Grab(α, P) * Id(X)) @ f @ (Id(Y) * Drop(β, Q)))`. -/
theorem mk_slot_eq_seeds {X Y P Q : C} (α β : UID) (f : P ⊗ X ⟶ Y ⊗ Q) :
    mk ⟨.slot α P, .slot β Q, f⟩ = base.map (λ_ X).inv ≫ GB.whiskerRight (grab α P) X ≫
      base.map f ≫ GB.whiskerLeft Y (drop β Q) ≫ base.map (ρ_ Y).hom :=
  mk_eq_seeds _

lemma whiskerLeft_comp (Z : C) {X Y W : C} (f : of X ⟶ of Y) (g : of Y ⟶ of W) :
    GB.whiskerLeft Z (f ≫ g) = GB.whiskerLeft Z f ≫ GB.whiskerLeft Z g := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  obtain ⟨⟨R, S, g⟩, rfl⟩ := exists_mk g
  refine mk_eq_of_reindexing (.refl _) (.refl _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerLeft, Tape.Reindexing.iso, Tape.obj,
    Iso.refl_hom, Iso.refl_inv]
  rw [braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ R.obj ◁ (β_ P.obj Z).hom ▷ X ⊗≫
        ((β_ R.obj Z).hom ▷ (P.obj ⊗ X) ≫ (Z ⊗ R.obj) ◁ f) ⊗≫ Z ◁ g ▷ Q.obj ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

lemma comp_whiskerRight {X Y W : C} (f : of X ⟶ of Y) (g : of Y ⟶ of W) (Z : C) :
    GB.whiskerRight (f ≫ g) Z = GB.whiskerRight f Z ≫ GB.whiskerRight g Z := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  obtain ⟨⟨R, S, g⟩, rfl⟩ := exists_mk g
  refine mk_eq_of_reindexing (.refl _) (.refl _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, Tape.Reindexing.iso, Tape.obj,
    Iso.refl_hom, Iso.refl_inv]
  rw [braiding_tensor_left_hom]
  calc _ = 𝟙 _ ⊗≫ R.obj ◁ f ▷ Z ⊗≫
        (g ▷ (Q.obj ⊗ Z) ≫ (W ⊗ S.obj) ◁ (β_ Q.obj Z).hom) ⊗≫
          W ◁ (β_ S.obj Z).hom ▷ Q.obj ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

lemma whiskerLeft_id (Z X : C) : GB.whiskerLeft Z (𝟙 (of X)) = 𝟙 (of (Z ⊗ X)) := by
  simpa using whiskerLeft_base Z (𝟙 X)

lemma id_whiskerRight (X Z : C) : GB.whiskerRight (𝟙 (of X)) Z = 𝟙 (of (X ⊗ Z)) := by
  simpa using whiskerRight_base (𝟙 X) Z

@[reassoc]
lemma associator_naturality_left {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    GB.whiskerRight (GB.whiskerRight f Y) Z ≫ base.map (α_ X' Y Z).hom =
      base.map (α_ X Y Z).hom ≫ GB.whiskerRight f (Y ⊗ Z) := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, baseTriplet, Tape.Reindexing.unitSwap,
    Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  rw [braiding_tensor_right_hom]
  monoidal

@[reassoc]
lemma associator_naturality_middle (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    GB.whiskerRight (GB.whiskerLeft X f) Z ≫ base.map (α_ X Y' Z).hom =
      base.map (α_ X Y Z).hom ≫ GB.whiskerLeft X (GB.whiskerRight f Z) := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, GBTriplet.whiskerLeft, baseTriplet,
    Tape.Reindexing.unitSwap, Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  monoidal

@[reassoc]
lemma associator_naturality_right (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    GB.whiskerLeft (X ⊗ Y) f ≫ base.map (α_ X Y Z').hom =
      base.map (α_ X Y Z).hom ≫ GB.whiskerLeft X (GB.whiskerLeft Y f) := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerLeft, baseTriplet, Tape.Reindexing.unitSwap,
    Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  rw [braiding_tensor_right_hom]
  monoidal

lemma leftUnitor_naturality {X Y : C} (f : of X ⟶ of Y) :
    GB.whiskerLeft (𝟙_ C) f ≫ base.map (λ_ Y).hom = base.map (λ_ X).hom ≫ f := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerLeft, baseTriplet, Tape.Reindexing.unitSwap,
    Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  rw [braiding_tensorUnit_right]
  monoidal

lemma rightUnitor_naturality {X Y : C} (f : of X ⟶ of Y) :
    GB.whiskerRight f (𝟙_ C) ≫ base.map (ρ_ Y).hom = base.map (ρ_ X).hom ≫ f := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, baseTriplet, Tape.Reindexing.unitSwap,
    Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv]
  rw [braiding_tensorUnit_right]
  monoidal

/-- The identity beside `g` followed by `f` beside the identity is the paper's product. -/
lemma whiskerLeft_comp_whiskerRight_mk {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    GB.whiskerLeft X (mk s) ≫ GB.whiskerRight (mk t) W = mk (t.tensor s) :=
  mk_eq_mk.2 (GBTriplet.NamedRel.whiskerLeft_comp_whiskerRight t s)

lemma whiskerRight_comp_braiding {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    GB.whiskerRight f Z ≫ base.map (β_ Y Z).hom = base.map (β_ X Z).hom ≫ GB.whiskerLeft Z f := by
  obtain ⟨⟨P, Q, f⟩, rfl⟩ := exists_mk f
  refine mk_eq_of_reindexing (.unitSwap _) (.unitSwap _) ?_
  dsimp only [GBTriplet.comp, GBTriplet.whiskerRight, GBTriplet.whiskerLeft, baseTriplet,
    Tape.Reindexing.unitSwap, Tape.Reindexing.iso, Tape.obj, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv]
  calc _ = 𝟙 _ ⊗≫ (f ▷ Z ≫ (β_ (Y ⊗ Q.obj) Z).hom) ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_left_hom]; monoidal
    _ = _ := by rw [BraidedCategory.braiding_naturality_left, braiding_tensor_left_hom]; monoidal

end GB

end Braided

section Symmetric

variable [SymmetricCategory C]

namespace GBTriplet

private lemma whiskerRight_comp_whiskerLeft_aux {X Y Z W P Q R S : C} (f : P ⊗ X ⟶ Y ⊗ Q)
    (g : R ⊗ Z ⟶ W ⊗ S) :
    (α_ R P (X ⊗ Z)).hom ≫ R ◁ ((α_ P X Z).inv ≫ f ▷ Z ≫ (α_ Y Q Z).hom ≫ Y ◁ (β_ Q Z).hom ≫
      (α_ Y Z Q).inv) ≫ (α_ R (Y ⊗ Z) Q).inv ≫
      ((α_ R Y Z).inv ≫ (β_ R Y).hom ▷ Z ≫ (α_ Y R Z).hom ≫ Y ◁ g ≫ (α_ Y W S).inv) ▷ Q ≫
      (α_ (Y ⊗ W) S Q).hom =
    (β_ R P).hom ▷ (X ⊗ Z) ≫ (tensorμ P R X Z ≫ (f ⊗ₘ g) ≫ tensorμ Y Q W S) ≫
      (Y ⊗ W) ◁ (β_ Q S).hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ (β_ R (P ⊗ X)).hom ▷ Z ⊗≫ (f ▷ R) ▷ Z ⊗≫ (Y ⊗ Q) ◁ g ⊗≫
        Y ◁ (β_ Q (W ⊗ S)).hom ⊗≫ 𝟙 _ := by
          simp only [braiding_tensor_right_hom, tensorμ, tensorHom_def]
          monoidal
    _ = 𝟙 _ ⊗≫ ((β_ R (P ⊗ X)).hom ≫ f ▷ R) ▷ Z ⊗≫
        Y ◁ (Q ◁ g ≫ (β_ Q (W ⊗ S)).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (R ◁ f ≫ (β_ R (Y ⊗ Q)).hom) ▷ Z ⊗≫
        Y ◁ ((β_ Q (R ⊗ Z)).hom ≫ g ▷ Q) ⊗≫ 𝟙 _ := by
          rw [← braiding_naturality_right R f, braiding_naturality_right Q g]
    _ = 𝟙 _ ⊗≫ R ◁ f ▷ Z ⊗≫ (β_ R Y).hom ▷ Q ▷ Z ⊗≫
        Y ◁ ((β_ R Q).hom ≫ (β_ Q R).hom) ▷ Z ⊗≫ Y ◁ R ◁ (β_ Q Z).hom ⊗≫
        Y ◁ g ▷ Q ⊗≫ 𝟙 _ := by
          simp only [braiding_tensor_right_hom]
          monoidal
    _ = 𝟙 _ ⊗≫ R ◁ f ▷ Z ⊗≫ ((β_ R Y).hom ▷ (Q ⊗ Z) ≫ (Y ⊗ R) ◁ (β_ Q Z).hom) ⊗≫
        Y ◁ g ▷ Q ⊗≫ 𝟙 _ := by
          rw [SymmetricCategory.symmetry]
          monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `t` beside the identity followed by the identity beside `s` is the paper's product,
after the braiding that puts the grab tape $R \otimes P$ in the paper's order
$P \otimes R$. The proof uses the symmetry of `C`. -/
lemma NamedRel.whiskerRight_comp_whiskerLeft {X Y Z W : C} (t : GBTriplet X Y)
    (s : GBTriplet Z W) : NamedRel ((t.whiskerRight Z).comp (s.whiskerLeft Y)) (t.tensor s) := by
  obtain ⟨P, Q, f⟩ := t
  obtain ⟨R, S, g⟩ := s
  refine ⟨.braiding _ _, (Tape.Reindexing.braiding _ _).symm, ?_⟩
  dsimp only [Reparam, GBTriplet.comp, GBTriplet.whiskerLeft, GBTriplet.whiskerRight,
    GBTriplet.tensor, Tape.Reindexing.iso,
    Tape.obj, Iso.symm_inv]
  exact whiskerRight_comp_whiskerLeft_aux f g

end GBTriplet

namespace GB

/-- The product of `GB.tensorHom` is the paper's product `GBTriplet.tensor`. -/
lemma tensorHom_mk {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    GB.tensorHom (mk t) (mk s) = mk (t.tensor s) :=
  mk_eq_mk.2 (GBTriplet.NamedRel.whiskerRight_comp_whiskerLeft t s)

lemma whisker_exchange {X Y Z W : C} (f : of X ⟶ of Y) (g : of Z ⟶ of W) :
    GB.whiskerLeft X g ≫ GB.whiskerRight f W = GB.whiskerRight f Z ≫ GB.whiskerLeft Y g := by
  obtain ⟨t, rfl⟩ := exists_mk f
  obtain ⟨s, rfl⟩ := exists_mk g
  rw [whiskerLeft_comp_whiskerRight_mk]
  exact (tensorHom_mk t s).symm

/-- The monoidal structure of `GB C`, the paper's item "Products". The tensor of objects
is that of `C`, and the associator and unitors are those of `C` as tape-free seeds. -/
instance monoidalCategory : MonoidalCategory (GB C) where
  tensorObj X Y := of (X.as ⊗ Y.as)
  whiskerLeft X _ _ f := GB.whiskerLeft X.as f
  whiskerRight f Y := GB.whiskerRight f Y.as
  tensorHom f g := GB.tensorHom f g
  tensorUnit := of (𝟙_ C)
  associator X Y Z := base.mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := base.mapIso (λ_ X.as)
  rightUnitor X := base.mapIso (ρ_ X.as)
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change GB.whiskerRight _ _ ≫ GB.whiskerLeft _ _ = _
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change (GB.whiskerRight f₁ _ ≫ GB.whiskerLeft _ f₂) ≫
      (GB.whiskerRight g₁ _ ≫ GB.whiskerLeft _ g₂) =
      GB.whiskerRight (f₁ ≫ g₁) _ ≫ GB.whiskerLeft _ (f₂ ≫ g₂)
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
      ← Category.assoc (GB.whiskerLeft _ f₂), whisker_exchange, Category.assoc]
  whiskerLeft_id X Y := whiskerLeft_id X.as Y.as
  id_whiskerRight X Y := id_whiskerRight X.as Y.as
  associator_naturality f₁ f₂ f₃ := by
    change (GB.whiskerRight (GB.whiskerRight f₁ _ ≫ GB.whiskerLeft _ f₂) _ ≫
      GB.whiskerLeft _ f₃) ≫ base.map (α_ _ _ _).hom =
      base.map (α_ _ _ _).hom ≫ (GB.whiskerRight f₁ _ ≫
        GB.whiskerLeft _ (GB.whiskerRight f₂ _ ≫ GB.whiskerLeft _ f₃))
    rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_naturality_right, associator_naturality_middle_assoc,
      associator_naturality_left_assoc]
  leftUnitor_naturality f := leftUnitor_naturality f
  rightUnitor_naturality f := rightUnitor_naturality f
  pentagon W X Y Z := by
    change GB.whiskerRight (base.map _) _ ≫ base.map _ ≫ GB.whiskerLeft _ (base.map _) =
      base.map _ ≫ base.map _
    rw [whiskerRight_base, whiskerLeft_base, ← base.map_comp, ← base.map_comp,
      ← base.map_comp, MonoidalCategory.pentagon]
  triangle X Y := by
    change base.map _ ≫ GB.whiskerLeft _ (base.map _) = GB.whiskerRight (base.map _) _
    rw [whiskerRight_base, whiskerLeft_base, ← base.map_comp, MonoidalCategory.triangle]

/-- `GB.base` is a monoidal functor whose unit and tensorator are identities. -/
def baseCoreMonoidal : (base : C ⥤ GB C).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X' := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact whiskerRight_base f X'
  μIso_hom_natural_right X' f := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact whiskerLeft_base X' f
  associativity X Y Z := by
    simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    rfl
  left_unitality X := by
    simp only [Iso.refl_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl
  right_unitality X := by
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl

instance baseMonoidal : (base : C ⥤ GB C).Monoidal :=
  baseCoreMonoidal.toMonoidal

lemma base_map_tensorHom {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    base.map (f ⊗ₘ g) = base.map f ⊗ₘ base.map g :=
  (tensorHom_base f g).symm

lemma whiskerLeft_comp_braiding (X : C) {Y Z : C} (f : of Y ⟶ of Z) :
    GB.whiskerLeft X f ≫ base.map (β_ X Z).hom = base.map (β_ X Y).hom ≫ GB.whiskerRight f X := by
  have h := whiskerRight_comp_braiding f X
  have sXY : base.map (β_ X Y).hom ≫ base.map (β_ Y X).hom = 𝟙 _ := by
    rw [← base.map_comp, SymmetricCategory.symmetry, base.map_id]
  have sZX : base.map (β_ Z X).hom ≫ base.map (β_ X Z).hom = 𝟙 _ := by
    rw [← base.map_comp, SymmetricCategory.symmetry, base.map_id]
  calc _ = (base.map (β_ X Y).hom ≫ base.map (β_ Y X).hom) ≫ GB.whiskerLeft X f ≫
        base.map (β_ X Z).hom := by rw [sXY, Category.id_comp]
    _ = base.map (β_ X Y).hom ≫ (base.map (β_ Y X).hom ≫ GB.whiskerLeft X f) ≫
        base.map (β_ X Z).hom := by simp only [Category.assoc]
    _ = base.map (β_ X Y).hom ≫ (GB.whiskerRight f X ≫ base.map (β_ Z X).hom) ≫
        base.map (β_ X Z).hom := by rw [h]
    _ = _ := by rw [Category.assoc, sZX, Category.comp_id]

/-- The braiding of `GB C`, that of `C` as tape-free seeds. -/
instance braidedCategory : BraidedCategory (GB C) where
  braiding X Y := base.mapIso (β_ X.as Y.as)
  braiding_naturality_right X _ _ f := whiskerLeft_comp_braiding X.as f
  braiding_naturality_left f Z := whiskerRight_comp_braiding f Z.as
  hexagon_forward X Y Z := by
    change base.map _ ≫ base.map _ ≫ base.map _ =
      GB.whiskerRight (base.map _) _ ≫ base.map _ ≫ GB.whiskerLeft _ (base.map _)
    rw [whiskerRight_base, whiskerLeft_base, ← base.map_comp, ← base.map_comp,
      ← base.map_comp, ← base.map_comp]
    exact congrArg base.map (BraidedCategory.hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z := by
    change base.map _ ≫ base.map _ ≫ base.map _ =
      GB.whiskerLeft _ (base.map _) ≫ base.map _ ≫ GB.whiskerRight (base.map _) _
    rw [whiskerRight_base, whiskerLeft_base, ← base.map_comp, ← base.map_comp,
      ← base.map_comp, ← base.map_comp]
    exact congrArg base.map (BraidedCategory.hexagon_reverse X.as Y.as Z.as)

/-- `GB C` is a symmetric monoidal category when `C` is. -/
instance symmetricCategory : SymmetricCategory (GB C) where
  symmetry X Y := (base.map_comp _ _).symm.trans
    ((congrArg base.map (SymmetricCategory.symmetry X.as Y.as)).trans (base.map_id _))

end GB

end Symmetric

end LeanNCD
