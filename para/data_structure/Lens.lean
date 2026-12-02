/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Lenses

The category `Lens C` of *Models are Morphisms*, the paper, appendix
"Optics, Lenses and Reverse Derivatives", paragraph "Lenses and reverse derivatives". A
lens `(f, f♯) : X ⊠ W^op ⟶ Y ⊠ Z^op` over a cartesian category `C` is a forward map
`f : X ⟶ Y` together with a reverse map `f♯ : X ⊗ Z ⟶ W`. The reverse map reads the
input `X` of the forward map, which the forward chain keeps as its residual.

the diagram library has no lens class. `para/processing/backprop.py:Taped` holds the same pair as two
rows of a `MultiCategory`, with the residual written to a tape.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- An object `X ⊠ W^op` of `Lens C`. The paper reads `fwd = X` forwards and `rev = W`
backwards. -/
@[ext]
structure Lens where
  fwd : C
  rev : C

namespace Lens

variable {C}

/-- A lens `(f, f♯) : X ⊠ W^op ⟶ Y ⊠ Z^op`, with `fwdMap = f : X ⟶ Y` and
`revMap = f♯ : X ⊗ Z ⟶ W`. -/
@[ext]
structure Hom (A B : Lens C) where
  fwdMap : A.fwd ⟶ B.fwd
  revMap : A.fwd ⊗ B.rev ⟶ A.rev

/-- The identity lens `(𝟙, π₂)`. Its reverse map passes the incoming value back. -/
def Hom.id (A : Lens C) : Hom A A where
  fwdMap := 𝟙 A.fwd
  revMap := snd A.fwd A.rev

/-- The composite of lenses, `(f, f♯) ; (g, g♯) = (f ; g, (x, z) ↦ f♯(x, g♯(f x, z)))`.
The forward maps run in order and the reverse maps in the opposite order. -/
def Hom.comp {A B D : Lens C} (F : Hom A B) (G : Hom B D) : Hom A D where
  fwdMap := F.fwdMap ≫ G.fwdMap
  revMap := lift (fst _ _) (lift (fst _ _ ≫ F.fwdMap) (snd _ _) ≫ G.revMap) ≫ F.revMap

/-- `Lens C` is a category, with composition `Lens.Hom.comp` and identity `Lens.Hom.id`. -/
instance : Category (Lens C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp F := by
    ext
    · simp [Hom.comp, Hom.id]
    · simp [Hom.comp, Hom.id]
  comp_id F := by
    ext
    · simp [Hom.comp, Hom.id]
    · simp [Hom.comp, Hom.id]
  assoc F G K := by
    ext
    · simp [Hom.comp]
    · simp only [Hom.comp, Category.assoc]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.revMap) ?_)
      ext
      · simp
      · simp only [Category.assoc, lift_snd]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.revMap) ?_).trans
          (Category.assoc _ _ _))
        ext
        · simp
        · simp only [Category.assoc, lift_snd]
          exact (congrArg (· ≫ K.revMap) (by ext <;> simp)).trans (Category.assoc _ _ _)

@[ext]
lemma hom_ext {A B : Lens C} {F G : A ⟶ B} (h₁ : F.fwdMap = G.fwdMap)
    (h₂ : F.revMap = G.revMap) : F = G :=
  Hom.ext h₁ h₂

@[simp]
lemma id_fwdMap (A : Lens C) : Hom.fwdMap (𝟙 A) = 𝟙 A.fwd := rfl

@[simp]
lemma id_revMap (A : Lens C) : Hom.revMap (𝟙 A) = snd A.fwd A.rev := rfl

@[simp]
lemma comp_fwdMap {A B D : Lens C} (F : A ⟶ B) (G : B ⟶ D) :
    (F ≫ G).fwdMap = F.fwdMap ≫ G.fwdMap := rfl

@[simp]
lemma comp_revMap {A B D : Lens C} (F : A ⟶ B) (G : B ⟶ D) :
    (F ≫ G).revMap =
      lift (fst _ _) (lift (fst _ _ ≫ F.fwdMap) (snd _ _) ≫ G.revMap) ≫ F.revMap := rfl

/-- The lens with forward map `f` and reverse map `f♯`, as a morphism of `Lens C`. -/
def mk' {X W Y Z : C} (f : X ⟶ Y) (fSharp : X ⊗ Z ⟶ W) : (⟨X, W⟩ : Lens C) ⟶ ⟨Y, Z⟩ :=
  ⟨f, fSharp⟩

end Lens

end LeanNCD
