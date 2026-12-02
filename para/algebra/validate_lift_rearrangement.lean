/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.LiftRearrangement

namespace LeanNCD

open CategoryTheory MonoidalCategory

example {C : Type} [Category C] [CartesianMonoidalCategory C] {m n : ℕ}
    (φ : Fin m → Fin n) (X : C) :
    reindex φ X = (liftFinTensorIso n X).hom ≫ rearrange φ (fun _ => X) ≫
      (liftFinTensorIso m X).inv := by
  rw [← Category.assoc, ← reindex_eq_rearrange, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end LeanNCD
