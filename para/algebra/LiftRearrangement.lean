/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.LiftFin
import para.algebra.FinRearrangement

/-!
# The reindexings of the lift are the rearrangements of a constant family

The subject of this file is the lift $[X; n]$ of *Weaves, Wires, and Morphisms*
(`algebra/Lift.lean`), the product of $n$ copies of $X$, bracketed to the left. It relates
the reindexings of the lift to the rearrangements of the taped category. The ordered product
`finTensor` of `para/algebra/FinRearrangement.lean` brackets to the right and ends with the
unit. In a cartesian monoidal category `liftFinTensorIso` identifies the two, position by
position. Under that isomorphism the reindexing $[X; \varphi]$ of `algebra/LiftFin.lean` is
the rearrangement $[\varphi]$ of the constant family at $X$ (`reindex_eq_rearrange`), and the
lift of a morphism is the product of the constant family of that morphism
(`lift_eq_finTensorMap`). The reindexings of the lifting category and the rearrangements of
the taped category are therefore the same Fin maps acting in the same way.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

section Lifting

open CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The isomorphism between the lift $[X; n]$ and the ordered product of $n$ copies of $X$,
which sends position `i` to position `i`. -/
def liftFinTensorIso (n : ℕ) (X : C) :
    (liftFunctor C n).obj X ≅ finTensor (fun _ : Fin n => X) where
  hom := finLift (fun i => liftProj n X i)
  inv := liftTuple n (fun i => finProj (fun _ : Fin n => X) i)
  hom_inv_id := liftHom_ext n fun i => by simp
  inv_hom_id := finHom_ext fun i => by simp

/-- The isomorphism `liftFinTensorIso` followed by the projection onto position `i` is the
projection of the lift onto position `i`. -/
@[reassoc (attr := simp)]
theorem liftFinTensorIso_hom_proj (n : ℕ) (X : C) (i : Fin n) :
    (liftFinTensorIso n X).hom ≫ finProj _ i = liftProj n X i :=
  finLift_proj _ i

/-- The reindexing $[X; \varphi]$ of the lift is the rearrangement $[\varphi]$ of the
constant family at $X$. -/
theorem reindex_eq_rearrange {m n : ℕ} (φ : Fin m → Fin n) (X : C) :
    reindex φ X ≫ (liftFinTensorIso m X).hom =
      (liftFinTensorIso n X).hom ≫ rearrange φ (fun _ : Fin n => X) :=
  finHom_ext fun j => by simp

/-- The lift $[f; n]$ is the product of the constant family at $f$. -/
theorem lift_eq_finTensorMap (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ (liftFinTensorIso n Y).hom =
      (liftFinTensorIso n X).hom ≫ finTensorMap (fun _ : Fin n => f) :=
  finHom_ext fun j => by simp

end Lifting

end LeanNCD
