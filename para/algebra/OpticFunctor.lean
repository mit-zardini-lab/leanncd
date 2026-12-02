/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.MultidirectionalTaped
import para.data_structure.LensMonoidal
import para.data_structure.Optic

/-!
# The functor from the multidirectional taped category into optics

*Models are Morphisms*, the paper, appendix "Optics, Lenses and Reverse
Derivatives", states a theorem: under the assumptions (A1) to (A3), sending a
multidirectional taped expression $F$ to the optic $\langle F^{\rightarrow} \mid
F^{\leftarrow} \rangle_M$ is a functor $\Phi : \mathcal{M}(\mathcal{C}) \to
\mathrm{Optic}(\mathcal{C})$.

This file builds $\Phi$ for a cartesian category `C` with the lift principle
`FreeDirectedTapedCategory.lift`. The lift needs a monoidal target and a strong monoidal
functor out of the families of objects. `Lens C` carries the monoidal structure of
`para/data_structure/LensMonoidal.lean`, and `MultidirectionalCategory.baseLens` sends
$f \boxtimes g^{\mathrm{op}}$ to the base lens. A transfer goes to the lens
`Lens.transferLens P`, whose reverse map loads the value its forward map saved.
`MultidirectionalCategory.toLens` is the resulting functor into lenses, and
`MultidirectionalCategory.toOptic` composes it with `Lens.toOptic`, which is $\Phi$.

The assumptions (A2) and (A3) of the paper are not relations of the free construction.
They hold in the image of $\Phi$: `toLens_transferMerge`, `toOptic_transferMerge`,
`toLens_transfer_unit` and `toOptic_transfer_unit` state (A2), and
`toLens_transfer_sliding` and `toOptic_transfer_sliding` state (A3). Each statement about
$\Phi$ follows from the one about `toLens` by applying `Lens.toOptic`.
`para/algebra/OpticNormalForm.lean` proves that neither holds in the free construction and
states the normal form lemma in the image of $\Phi$. `glue_eq_ev_of_toOptic_eq` proves that
gluing factors through optics.

`Optic C` has no monoidal structure in this project, so $\Phi$ for a symmetric monoidal
category that is not cartesian is not built. The vault note
the project notes Functor.md` records which of (A1) to (A3) became definitions, which
became theorems, and which remain.

the diagram library has no counterpart. `para/processing/backprop.py` builds the forward and the backward
pass and joins them by a tape without passing through optics.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe v u

namespace Lens

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The lens of the transfer $\tau(P) : P \boxtimes P^{\mathrm{op}} \to \mathbf{1} \boxtimes
\mathbf{1}$. The forward map discards `P`, which the lens keeps as its input, and the
reverse map returns that input. -/
def transferLens (P : C) : (⟨P, P⟩ : Lens C) ⟶ ⟨𝟙_ C, 𝟙_ C⟩ :=
  ⟨toUnit P, fst P (𝟙_ C)⟩

/-- Two transfers side by side are the transfer of the product, up to the unitor of the
unit. The equation is the first half of (A2), "Transfers merge", of
the paper: $\tau(P) \otimes \tau(P') = \tau(P \otimes P')$. It holds in
lenses without the symmetry the paper mentions, since products of lenses are formed chain by
chain. -/
lemma transferLens_tensor (P P' : C) :
    (transferLens P ⊗ₘ transferLens P') ≫ (λ_ (⟨𝟙_ C, 𝟙_ C⟩ : Lens C)).hom =
      transferLens (P ⊗ P') := by
  ext
  simp [transferLens]

/-- The transfer of the unit object is the identity. The equation is the second half of
(A2), "Transfers merge", of the paper:
$\tau(\mathbf{1}) = \mathrm{id}_{\mathbf{1} \boxtimes \mathbf{1}}$. -/
lemma transferLens_unit : transferLens (𝟙_ C) = 𝟙 (⟨𝟙_ C, 𝟙_ C⟩ : Lens C) := by
  ext

/-- The sliding of transfers in lenses:
$(h \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(M') = (\mathrm{id} \boxtimes
h^{\mathrm{op}}) ; \tau(M)$ for `h : M ⟶ M'`. The equation is (A3), "Transfers slide", of
the paper. -/
lemma base_comp_transferLens {M M' : C} (h : M ⟶ M') :
    base h (𝟙 M') ≫ transferLens M' = base (𝟙 M) h ≫ transferLens M := by
  ext
  simp [transferLens, base]

end Lens

namespace MultidirectionalCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left side of (A2), "Transfers merge", of the paper,
$\tau(P) \otimes \tau(P')$, as a morphism
$(P \otimes P') \boxtimes (P \otimes P')^{\mathrm{op}} \to \mathbf{1} \boxtimes
\mathbf{1}$. The comparison `tensorObjIso` of (A1) splits the domain into the two factors,
the two transfers run side by side, and the unitor of the unit joins the two units of the
codomain. No symmetry of `C` enters, since the product of $\mathcal{M}(\mathcal{C})$ is
formed chain by chain. -/
def transferMerge (α α' : UID) (P P' : C) : obj (P ⊗ P') (P ⊗ P') ⟶ obj (𝟙_ C) (𝟙_ C) :=
  (tensorObjIso P P P' P').inv ≫ (transfer α P ⊗ₘ transfer α' P') ≫
    (tensorObjIso (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ base (λ_ (𝟙_ C)).hom (λ_ (𝟙_ C)).inv

end Monoidal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

variable (C) in
/-- The families $X \boxtimes W^{\mathrm{op}}$ of objects of the two chains. -/
abbrev Family := ∀ i, (MultidirectionalData.twoChain C).Chain i

/-- The object `X` of the forward chain of $X \boxtimes W^{\mathrm{op}}$. -/
abbrev fwdObj (X : Family C) : C := X .forward

/-- The object `W` of the reverse chain of $X \boxtimes W^{\mathrm{op}}$, read in `C`. -/
abbrev revObj (X : Family C) : C := unop (X .reverse : Cᵒᵖ)

/-- The forward part `f` of a family of morphisms $f \boxtimes g^{\mathrm{op}}$, as a
morphism of `C`. -/
def fwdHom {X Y : Family C} (f : X ⟶ Y) : fwdObj X ⟶ fwdObj Y := f .forward

/-- The reverse part `g` of a family of morphisms $f \boxtimes g^{\mathrm{op}}$, as a
morphism of `C` from the reverse object of the codomain to that of the domain. -/
def revHom {X Y : Family C} (f : X ⟶ Y) : revObj Y ⟶ revObj X :=
  (f .reverse : (X .reverse : Cᵒᵖ) ⟶ (Y .reverse : Cᵒᵖ)).unop

/-- `fwdHom` sends the identity to the identity. -/
@[simp] lemma fwdHom_id (X : Family C) : fwdHom (𝟙 X) = 𝟙 (fwdObj X) := rfl
@[simp] lemma revHom_id (X : Family C) : revHom (𝟙 X) = 𝟙 (revObj X) := rfl
@[simp] lemma fwdHom_comp {X Y Z : Family C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fwdHom (f ≫ g) = fwdHom f ≫ fwdHom g := rfl
@[simp] lemma revHom_comp {X Y Z : Family C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    revHom (f ≫ g) = revHom g ≫ revHom f := rfl
@[simp] lemma fwdHom_whiskerRight {X Y : Family C} (f : X ⟶ Y) (Z : Family C) :
    fwdHom (f ▷ Z) = fwdHom f ▷ fwdObj Z := rfl
@[simp] lemma revHom_whiskerRight {X Y : Family C} (f : X ⟶ Y) (Z : Family C) :
    revHom (f ▷ Z) = revHom f ▷ revObj Z := rfl
@[simp] lemma fwdHom_whiskerLeft (Z : Family C) {X Y : Family C} (f : X ⟶ Y) :
    fwdHom (Z ◁ f) = fwdObj Z ◁ fwdHom f := rfl
@[simp] lemma revHom_whiskerLeft (Z : Family C) {X Y : Family C} (f : X ⟶ Y) :
    revHom (Z ◁ f) = revObj Z ◁ revHom f := rfl
@[simp] lemma fwdHom_associator (X Y Z : Family C) :
    fwdHom (α_ X Y Z).hom = (α_ (fwdObj X) (fwdObj Y) (fwdObj Z)).hom := rfl
@[simp] lemma revHom_associator (X Y Z : Family C) :
    revHom (α_ X Y Z).hom = (α_ (revObj X) (revObj Y) (revObj Z)).inv := rfl
@[simp] lemma fwdHom_leftUnitor (X : Family C) :
    fwdHom (λ_ X).hom = (λ_ (fwdObj X)).hom := rfl
@[simp] lemma revHom_leftUnitor (X : Family C) :
    revHom (λ_ X).hom = (λ_ (revObj X)).inv := rfl
@[simp] lemma fwdHom_rightUnitor (X : Family C) :
    fwdHom (ρ_ X).hom = (ρ_ (fwdObj X)).hom := rfl
@[simp] lemma revHom_rightUnitor (X : Family C) :
    revHom (ρ_ X).hom = (ρ_ (revObj X)).inv := rfl

/-- The functor that sends a family $X \boxtimes W^{\mathrm{op}}$ to the lens object
`⟨X, W⟩` and a family of morphisms $f \boxtimes g^{\mathrm{op}}$ to the base lens. -/
@[reducible]
def baseLens : Family C ⥤ Lens C where
  obj X := ⟨fwdObj X, revObj X⟩
  map f := Lens.base (fwdHom f) (revHom f)
  map_id X := by
    rw [fwdHom_id, revHom_id]
    exact Lens.base_id (⟨fwdObj X, revObj X⟩ : Lens C)
  map_comp f g := by
    rw [fwdHom_comp, revHom_comp]
    exact (Lens.base_comp (C := C) _ _ _ _).symm

/-- `baseLens` sends $f \boxtimes g^{\mathrm{op}}$ to the base lens of `f` and `g`. -/
@[simp]
lemma baseLens_map {X Y : Family C} (f : X ⟶ Y) :
    baseLens.map f = Lens.base (fwdHom f) (revHom f) := rfl

/-- A lens whiskered on the right is its product with an identity lens. -/
lemma whiskerRight_eq {A B : Lens C} (F : A ⟶ B) (D : Lens C) :
    F ▷ D = Lens.tensorHom F (𝟙 D) := rfl

/-- A lens whiskered on the left is the product of an identity lens with it. -/
lemma whiskerLeft_eq (D : Lens C) {A B : Lens C} (F : A ⟶ B) :
    D ◁ F = Lens.tensorHom (𝟙 D) F := rfl

/-- `baseLens` is a strict monoidal functor. The product of two families is formed chain by
chain, and so is the product of two lens objects. -/
instance baseLens_monoidal : (baseLens (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Lens C))
      μIso := fun X Y => Iso.refl (baseLens.obj X ⊗ baseLens.obj Y)
      μIso_hom_natural_left := fun f X' => by
        simp only [Iso.refl_hom, fwdHom_whiskerRight, revHom_whiskerRight]
        erw [Category.comp_id, Category.id_comp, whiskerRight_eq, Lens.id_eq_base,
          Lens.tensorHom_base]
        simp only [tensorHom_id]
        rfl
      μIso_hom_natural_right := fun X' f => by
        simp only [Iso.refl_hom, fwdHom_whiskerLeft, revHom_whiskerLeft]
        erw [Category.comp_id, Category.id_comp, whiskerLeft_eq, Lens.id_eq_base,
          Lens.tensorHom_base]
        simp only [id_tensorHom]
        rfl
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom, fwdHom_associator, revHom_associator]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        simp only [Iso.refl_hom, fwdHom_leftUnitor, revHom_leftUnitor]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        simp only [Iso.refl_hom, fwdHom_rightUnitor, revHom_rightUnitor]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

/-- The image of a transfer of $\mathcal{M}(\mathcal{C})$ in lenses. The only transfers run
from the forward chain to the reverse chain, since the chains are distinct and the forward
chain precedes the reverse chain. The transfer of `P` on the forward chain to `Q` on the
reverse chain, with `P = unop Q`, goes to `Lens.transferLens P`. -/
def transferImage : ∀ {X Y : Family C}, (MultidirectionalData.twoChain C).Transfer X Y →
    (baseLens.obj X ⟶ baseLens.obj Y)
  | _, _, .mk _ .forward .reverse P Q h =>
    Lens.mk' (C := C) (X := P) (W := unop Q) (Y := 𝟙_ C) (Z := 𝟙_ C) (toUnit _)
      (fst _ _ ≫ eqToHom h.2.2)
  | _, _, .mk _ .forward .forward _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .reverse _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .forward _ _ h => False.elim (TwoChain.not_reverse_le_forward h.2.1)

/-- The functor $\mathcal{M}(\mathcal{C}) \to \mathrm{Lens}(\mathcal{C})$, given by the
lift principle from `baseLens` and `transferImage`. It is strong monoidal by
`FreeDirectedTapedCategory.lift_monoidal`. -/
def toLens : MultidirectionalCategory C ⥤ Lens C :=
  FreeDirectedTapedCategory.lift baseLens transferImage

/-- `toLens` is strong monoidal, by the lift principle. -/
instance toLens_monoidal : (toLens (C := C)).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal _ _

/-- `toLens` sends $X \boxtimes W^{\mathrm{op}}$ to the lens object `⟨X, W⟩`. -/
@[simp]
lemma toLens_obj (X W : C) : toLens.obj (obj X W) = ⟨X, W⟩ := rfl

/-- The base morphism $f \boxtimes g^{\mathrm{op}}$ goes to the base lens. -/
@[simp]
lemma toLens_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    toLens.map (base f g) = Lens.base f g := rfl

/-- The transfer $\tau(P)$ goes to `Lens.transferLens P`. -/
@[simp]
lemma toLens_transfer (α : UID) (P : C) :
    toLens.map (transfer α P) = Lens.transferLens P := by
  ext
  · exact toUnit_unique (X := P) _ _
  · exact Category.comp_id (fst P (𝟙_ C))

/-- The comparison of (A1) goes to the identity lens. -/
@[simp]
lemma toLens_tensorObjIso_hom (X W Y Z : C) :
    toLens.map (tensorObjIso X W Y Z).hom = 𝟙 (⟨X ⊗ Y, W ⊗ Z⟩ : Lens C) :=
  Lens.base_id (C := C) ⟨X ⊗ Y, W ⊗ Z⟩

/-- The inverse of the comparison of (A1) goes to the identity lens. -/
@[simp]
lemma toLens_tensorObjIso_inv (X W Y Z : C) :
    toLens.map (tensorObjIso X W Y Z).inv = 𝟙 (⟨X ⊗ Y, W ⊗ Z⟩ : Lens C) :=
  Lens.base_id (C := C) ⟨X ⊗ Y, W ⊗ Z⟩

/-- `toLens` sends a product of morphisms to the product of their lenses. -/
lemma toLens_tensorHom {A B A' B' : MultidirectionalCategory C} (g : A ⟶ B) (g' : A' ⟶ B') :
    toLens.map (g ⊗ₘ g') = toLens.map g ⊗ₘ toLens.map g' := by
  refine (FreeDirectedTapedCategory.lift_map_tensorHom baseLens transferImage g g').trans ?_
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- `toLens` sends a morphism beside an object to the lens beside the lens object. -/
lemma toLens_whiskerRight {A B : MultidirectionalCategory C} (g : A ⟶ B)
    (D : MultidirectionalCategory C) :
    toLens.map (g ▷ D) = toLens.map g ▷ toLens.obj D := by
  rw [← tensorHom_id, toLens_tensorHom, CategoryTheory.Functor.map_id, tensorHom_id]

/-- `toLens` sends an object beside a morphism to the lens object beside the lens. -/
lemma toLens_whiskerLeft (D : MultidirectionalCategory C) {A B : MultidirectionalCategory C}
    (g : A ⟶ B) : toLens.map (D ◁ g) = toLens.obj D ◁ toLens.map g := by
  rw [← id_tensorHom, toLens_tensorHom, CategoryTheory.Functor.map_id, id_tensorHom]

/-- The first half of (A2), "Transfers merge", of the paper, in lenses:
the lens of `transferMerge α α' P P'`, two transfers side by side, is the lens of the one
transfer $\tau(P \otimes P')$. -/
theorem toLens_transferMerge (α α' α'' : UID) (P P' : C) :
    toLens.map (transferMerge α α' P P') = toLens.map (transfer α'' (P ⊗ P')) := by
  rw [toLens_transfer, transferMerge, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    toLens_tensorHom, toLens_transfer, toLens_transfer, toLens_tensorObjIso_inv,
    toLens_tensorObjIso_hom, toLens_base]
  erw [Category.id_comp, Category.id_comp]
  exact Lens.transferLens_tensor P P'

/-- The second half of (A2), "Transfers merge", of the paper, in lenses:
the transfer of the unit is the identity. -/
theorem toLens_transfer_unit (α : UID) :
    toLens.map (transfer α (𝟙_ C)) = 𝟙 (toLens.obj (obj (𝟙_ C) (𝟙_ C))) := by
  rw [toLens_transfer]
  exact Lens.transferLens_unit

/-- (A3), "Transfers slide", of the paper, in lenses:
$(h \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(M') = (\mathrm{id} \boxtimes
h^{\mathrm{op}}) ; \tau(M)$ for `h : M ⟶ M'`, after `toLens`. -/
theorem toLens_transfer_sliding (α : UID) {M M' : C} (h : M ⟶ M') :
    toLens.map (base h (𝟙 M') ≫ transfer α M') = toLens.map (base (𝟙 M) h ≫ transfer α M) := by
  rw [Functor.map_comp, Functor.map_comp, toLens_base, toLens_base, toLens_transfer,
    toLens_transfer]
  exact Lens.base_comp_transferLens h

variable [BraidedCategory C]

/-- The functor $\Phi : \mathcal{M}(\mathcal{C}) \to \mathrm{Optic}(\mathcal{C})$ of the
paper, for a cartesian category `C`: the functor into lenses followed by `Lens.toOptic`. It
is a functor because the lift principle gives one, so no normal form is needed to define
it. -/
def toOptic : MultidirectionalCategory C ⥤ Optic C :=
  toLens ⋙ Lens.toOptic

/-- $\Phi$ sends $X \boxtimes W^{\mathrm{op}}$ to the optic object `⟨X, W⟩`. -/
@[simp]
lemma toOptic_obj (X W : C) : toOptic.obj (obj X W) = ⟨X, W⟩ := rfl

/-- $\Phi$ sends the base morphism $f \boxtimes g^{\mathrm{op}}$ to the base optic
`Optic.base f g`, whose residual is the unit. -/
lemma toOptic_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    toOptic.map (base f g) = Optic.base f g := by
  change Lens.toOptic.map (Lens.base f g) = _
  refine (Optic.Rep.toHom_eq_of_slide (A := ⟨X, W⟩) (B := ⟨Y, Z⟩) (toUnit X) _ _ _ _ ?_ ?_).symm
  · ext
    simp
  · simp only [Lens.base_revMap, whiskerRight_toUnit_comp_leftUnitor_hom_assoc]

/-- $\Phi$ sends the transfer $\tau(P)$ to the transfer optic `Optic.transfer P`, whose
residual is `P`. -/
lemma toOptic_transfer (α : UID) (P : C) :
    toOptic.map (transfer α P) = Optic.transfer P := by
  change Lens.toOptic.map (toLens.map (transfer α P)) = _
  rw [toLens_transfer]
  refine congrArg Optic.Rep.toHom ?_
  change (⟨P, lift (toUnit P) (𝟙 P), fst P (𝟙_ C)⟩ : Optic.Rep ⟨P, P⟩ ⟨𝟙_ C, 𝟙_ C⟩) =
    ⟨P, (λ_ P).inv, (ρ_ P).hom⟩
  congr 1
  · ext
    simp
  · exact (CartesianMonoidalCategory.rightUnitor_hom P).symm

/-- The first half of (A2), "Transfers merge", of the paper, in the image
of $\Phi$: two transfers side by side, joined by the unitor of the unit, go to the optic of
the one transfer $\tau(P \otimes P')$. The paper states (A2) "up to the symmetry of
$\mathcal{C}$". The statement here uses no symmetry. In the free
construction the two sides differ, as `transferMerge_ne_transfer` of
`para/algebra/OpticNormalForm.lean` proves. -/
theorem toOptic_transferMerge (α α' α'' : UID) (P P' : C) :
    toOptic.map (transferMerge α α' P P') = toOptic.map (transfer α'' (P ⊗ P')) :=
  congrArg Lens.toOptic.map (toLens_transferMerge α α' α'' P P')

/-- The second half of (A2), "Transfers merge", of the paper, in the
image of $\Phi$: $\Phi(\tau(\mathbf{1}))$ is the identity optic. In the free construction
the two sides differ, as `transfer_unit_ne_id` of `para/algebra/OpticNormalForm.lean`
proves. -/
theorem toOptic_transfer_unit (α : UID) :
    toOptic.map (transfer α (𝟙_ C)) = 𝟙 (toOptic.obj (obj (𝟙_ C) (𝟙_ C))) :=
  (congrArg Lens.toOptic.map (toLens_transfer_unit α)).trans (Lens.toOptic.map_id _)

/-- (A3), "Transfers slide", of the paper, in the image of $\Phi$:
$\Phi((h \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(M')) = \Phi((\mathrm{id} \boxtimes
h^{\mathrm{op}}) ; \tau(M))$ for `h : M ⟶ M'`. The free construction $\mathcal{M}(\mathcal{C})$
does not identify the two sides, as `transfer_sliding_not_derivable` of
`para/algebra/OpticNormalForm.lean` proves. -/
lemma toOptic_transfer_sliding (α : UID) {M M' : C} (h : M ⟶ M') :
    toOptic.map (base h (𝟙 M') ≫ transfer α M') =
      toOptic.map (base (𝟙 M) h ≫ transfer α M) :=
  congrArg Lens.toOptic.map (toLens_transfer_sliding α h)

/-- The glue of a multidirectional taped expression, `ev ∘ Φ` of the paper. It runs every
forward morphism before every reverse one, and gives a morphism
`X ⊗ Z ⟶ Y ⊗ W` of `C` for an expression `X ⊠ W^op ⟶ Y ⊠ Z^op`. Its domain depends on
the codomain of the expression, so two composable expressions have glues that do not
compose, and glue is no functor. When the glues are composable, glue still does not
preserve composition, as `glue_comp_ne_comp_glue` of `para/algebra/OpticNormalForm.lean`
proves. -/
def glue {A B : MultidirectionalCategory C} (F : A ⟶ B) :
    (toOptic.obj A).fwd ⊗ (toOptic.obj B).rev ⟶ (toOptic.obj B).fwd ⊗ (toOptic.obj A).rev :=
  Optic.ev (toOptic.map F)

/-- Gluing factors through optics. If a representative `R` has the class $\Phi(F)$, the glue
of `F` is $(R^{\rightarrow} \otimes \mathrm{id}_Z) ; (\mathrm{id}_Y \otimes R^{\leftarrow})$,
read off `R`. The value does not depend on the representative, since `Optic.ev` is well
defined on classes. -/
theorem glue_eq_ev_of_toOptic_eq {A B : MultidirectionalCategory C} (F : A ⟶ B)
    (R : Optic.Rep (toOptic.obj A) (toOptic.obj B)) (hR : toOptic.map F = R.toHom) :
    glue F = R.fwdMap ▷ (toOptic.obj B).rev ≫ (α_ _ _ _).hom ≫ (toOptic.obj B).fwd ◁ R.revMap := by
  rw [glue, hR]
  rfl

/-- The glue of a composite of two base morphisms is the glue of one base morphism, whose
reverse part runs `g'` before `g`. The glue of each factor runs `g` and `g'` in the
other order when the two glues are composed, so glue does not preserve composition. -/
theorem glue_base_comp {X W Y Z U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (f' : Y ⟶ U) (g' : V ⟶ Z) :
    glue (base f g ≫ base f' g') = glue (base (f ≫ f') (g' ≫ g)) := by
  rw [base_comp]

/-- Gluing a transfer joins its save and its load into one wire. -/
lemma glue_transfer (α : UID) (P : C) :
    glue (transfer α P) = (λ_ P).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (ρ_ P).hom := by
  rw [glue, toOptic_transfer]
  rfl

/-- Gluing a base morphism $f \boxtimes g^{\mathrm{op}}$ runs `f` beside `g`, up to
unitors. -/
lemma glue_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    glue (base f g) = (f ≫ (ρ_ Y).inv) ▷ Z ≫ (α_ Y (𝟙_ C) Z).hom ≫ Y ◁ ((λ_ Z).hom ≫ g) := by
  rw [glue, toOptic_base]
  rfl

end MultidirectionalCategory

end LeanNCD
