/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import para.data_structure.Lens

/-!
# The monoidal product of lenses

*Models are Morphisms*, the paper, appendix "Optics, Lenses and Reverse
Derivatives", assumes (A1) that products act chain by chain,
$(X \boxtimes W^{\mathrm{op}}) \otimes (Y \boxtimes Z^{\mathrm{op}}) = (X \otimes Y)
\boxtimes (W \otimes Z)^{\mathrm{op}}$. This file gives `Lens C` that monoidal structure for
a cartesian category `C`. The product of two lenses runs the two forward maps side by side,
and its reverse map runs each reverse map on its own part of the input and of the incoming
value. The associators and unitors are the base lenses `Lens.base` of the associators and
unitors of `C`.

the diagram library has no lens class, and `para/processing/backprop.py` takes the product of two
backward passes as the product of their morphisms.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

namespace Lens

/-- The base lens $f \boxtimes g^{\mathrm{op}} : X \boxtimes W^{\mathrm{op}} \to Y \boxtimes
Z^{\mathrm{op}}$, for `f : X ⟶ Y` and `g : Z ⟶ W`. Its reverse map ignores the input of the
forward map. -/
def base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) : (⟨X, W⟩ : Lens C) ⟶ ⟨Y, Z⟩ :=
  ⟨f, snd X Z ≫ g⟩

@[simp]
lemma base_fwdMap {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) : (base f g).fwdMap = f := rfl

@[simp]
lemma base_revMap {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (base f g).revMap = snd X Z ≫ g := rfl

/-- Base lenses compose chain by chain, the reverse chain in the opposite order. -/
lemma base_comp {X W Y Z U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (f' : Y ⟶ U) (g' : V ⟶ Z) :
    base f g ≫ base f' g' = base (f ≫ f') (g' ≫ g) := by
  ext <;> simp [base]

lemma base_id (A : Lens C) : base (𝟙 A.fwd) (𝟙 A.rev) = 𝟙 A := by
  ext <;> simp [base]

/-- The isomorphism of lenses given by two isomorphisms of `C`, one on each chain. -/
@[simps]
def baseIso {X W Y Z : C} (e : X ≅ Y) (e' : W ≅ Z) : (⟨X, W⟩ : Lens C) ≅ ⟨Y, Z⟩ where
  hom := base e.hom e'.inv
  inv := base e.inv e'.hom
  hom_inv_id := by
    rw [base_comp, e.hom_inv_id, e'.hom_inv_id]
    exact base_id (⟨X, W⟩ : Lens C)
  inv_hom_id := by
    rw [base_comp, e.inv_hom_id, e'.inv_hom_id]
    exact base_id (⟨Y, Z⟩ : Lens C)

/-- The product of two lenses. The forward maps run side by side, and each reverse map
reads its own part of the input and of the incoming value. -/
def tensorHom {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    (⟨A.fwd ⊗ A'.fwd, A.rev ⊗ A'.rev⟩ : Lens C) ⟶ ⟨B.fwd ⊗ B'.fwd, B.rev ⊗ B'.rev⟩ :=
  ⟨F.fwdMap ⊗ₘ G.fwdMap,
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ F.revMap)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ G.revMap)⟩

@[simp]
lemma tensorHom_fwdMap {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    (tensorHom F G).fwdMap = F.fwdMap ⊗ₘ G.fwdMap := rfl

@[simp]
lemma tensorHom_revMap {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    (tensorHom F G).revMap =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ F.revMap)
        (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ G.revMap) := rfl

/-- The product of two base lenses is the base lens of the products. -/
lemma tensorHom_base {X W Y Z X' W' Y' Z' : C} (f : X ⟶ Y) (g : Z ⟶ W) (f' : X' ⟶ Y')
    (g' : Z' ⟶ W') : tensorHom (base f g) (base f' g') = base (f ⊗ₘ f') (g ⊗ₘ g') := by
  ext <;> simp [base]

/-- The chainwise product of lenses, with the base lenses of the associators and unitors of
`C`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Lens C) where
  tensorObj A B := ⟨A.fwd ⊗ B.fwd, A.rev ⊗ B.rev⟩
  tensorHom := tensorHom
  whiskerLeft A _ _ G := tensorHom (𝟙 A) G
  whiskerRight F B := tensorHom F (𝟙 B)
  tensorUnit := ⟨𝟙_ C, 𝟙_ C⟩
  associator A B D := baseIso (α_ A.fwd B.fwd D.fwd) (α_ A.rev B.rev D.rev)
  leftUnitor A := baseIso (λ_ A.fwd) (λ_ A.rev)
  rightUnitor A := baseIso (ρ_ A.fwd) (ρ_ A.rev)

@[simp]
lemma tensorObj_fwd (A B : Lens C) : (A ⊗ B).fwd = A.fwd ⊗ B.fwd := rfl

@[simp]
lemma tensorObj_rev (A B : Lens C) : (A ⊗ B).rev = A.rev ⊗ B.rev := rfl

@[simp]
lemma tensorUnit_fwd : (𝟙_ (Lens C)).fwd = 𝟙_ C := rfl

@[simp]
lemma tensorUnit_rev : (𝟙_ (Lens C)).rev = 𝟙_ C := rfl

lemma tensorHom_eq {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    F ⊗ₘ G = tensorHom F G := rfl

@[simp]
lemma tensorHom_fwdMap' {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    (F ⊗ₘ G).fwdMap = F.fwdMap ⊗ₘ G.fwdMap := rfl

@[simp]
lemma tensorHom_revMap' {A B A' B' : Lens C} (F : A ⟶ B) (G : A' ⟶ B') :
    (F ⊗ₘ G).revMap =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ F.revMap)
        (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ G.revMap) := rfl

@[simp]
lemma associator_hom_eq (A B D : Lens C) :
    (α_ A B D).hom = base (α_ A.fwd B.fwd D.fwd).hom (α_ A.rev B.rev D.rev).inv := rfl

@[simp]
lemma associator_inv_eq (A B D : Lens C) :
    (α_ A B D).inv = base (α_ A.fwd B.fwd D.fwd).inv (α_ A.rev B.rev D.rev).hom := rfl

@[simp]
lemma leftUnitor_hom_eq (A : Lens C) :
    (λ_ A).hom = base (λ_ A.fwd).hom (λ_ A.rev).inv := rfl

@[simp]
lemma leftUnitor_inv_eq (A : Lens C) :
    (λ_ A).inv = base (λ_ A.fwd).inv (λ_ A.rev).hom := rfl

@[simp]
lemma rightUnitor_hom_eq (A : Lens C) :
    (ρ_ A).hom = base (ρ_ A.fwd).hom (ρ_ A.rev).inv := rfl

@[simp]
lemma rightUnitor_inv_eq (A : Lens C) :
    (ρ_ A).inv = base (ρ_ A.fwd).inv (ρ_ A.rev).hom := rfl

/-- The tactic that proves an equation of reverse maps of lenses. It splits a morphism into
a product into its projections, and cancels a common reverse map at the end. -/
macro "lens_rev_ext" : tactic => `(tactic|
  (simp [tensorHom_eq, CartesianMonoidalCategory.leftUnitor_hom,
      CartesianMonoidalCategory.rightUnitor_hom] <;>
    repeat' (first | (ext <;> simp) | (simp only [← Category.assoc]; congr 1))))

lemma id_eq_base (A : Lens C) : 𝟙 A = base (𝟙 A.fwd) (𝟙 A.rev) := (base_id A).symm

/-- `Lens C` is a monoidal category, with products formed chain by chain. This is the
paper's assumption (A1) for lenses, proved. -/
instance monoidalCategory : MonoidalCategory (Lens C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun A B => by ext <;> simp [tensorHom_eq])
    (tensorHom_comp_tensorHom := fun F₁ F₂ G₁ G₂ => by
      ext
      · simp [tensorHom_eq]
      · dsimp only [tensorObj_fwd, tensorObj_rev, tensorUnit_fwd, tensorUnit_rev]
        lens_rev_ext)
    (associator_naturality := fun F₁ F₂ F₃ => by
      ext
      · simp [tensorHom_eq]
      · dsimp only [tensorObj_fwd, tensorObj_rev, tensorUnit_fwd, tensorUnit_rev]
        lens_rev_ext)
    (leftUnitor_naturality := fun F => by
      ext
      · simp [tensorHom_eq]
      · dsimp only [tensorObj_fwd, tensorObj_rev, tensorUnit_fwd, tensorUnit_rev]
        lens_rev_ext)
    (rightUnitor_naturality := fun F => by
      ext
      · simp [tensorHom_eq]
      · dsimp only [tensorObj_fwd, tensorObj_rev, tensorUnit_fwd, tensorUnit_rev]
        lens_rev_ext)
    (pentagon := fun A B D E => by
      simp only [associator_hom_eq, tensorHom_eq, id_eq_base, tensorHom_base, base_comp]
      dsimp only [tensorObj_fwd, tensorObj_rev]
      congr 1 <;> monoidal)
    (triangle := fun A B => by
      simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, tensorHom_eq,
        id_eq_base, tensorHom_base, base_comp]
      dsimp only [tensorObj_fwd, tensorObj_rev, tensorUnit_fwd, tensorUnit_rev]
      congr 1 <;> monoidal)

end Lens

end LeanNCD
