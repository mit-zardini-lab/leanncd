/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.LiftFin
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of Fin reindexings acting on a lift

The checks evaluate reindexings on the lift of `ℕ` in the category of types, where the lift
over an axis of size two is `(PUnit × ℕ) × ℕ`. The swap of two positions exchanges the
entries, the constant function copies, and a thinning deletes. A lifted function commutes
with the swap, which is the equivariance of a broadcast.
-/

set_option linter.hashCommand false

namespace LeanNCD

namespace ValidateLiftFin

open CategoryTheory MonoidalCategory

example (a b : ℕ) :
    reindex (C := Type) (m := 2) (n := 2) Fin.rev ℕ ((PUnit.unit, a), b) =
      ((PUnit.unit, b), a) := rfl

example (a : ℕ) :
    reindex (C := Type) (m := 2) (n := 1) (fun _ => 0) ℕ (PUnit.unit, a) =
      ((PUnit.unit, a), a) := rfl

example (a : ℕ) :
    reindex (C := Type) (m := 0) (n := 1) Fin.elim0 ℕ (PUnit.unit, a) = PUnit.unit := rfl

example (a b : ℕ) :
    Thinning.reindexMono (C := Type) (Thinning.skip (Thinning.keep Thinning.nil)) ℕ
      ((PUnit.unit, a), b) = (PUnit.unit, a) := rfl

example (a b : ℕ) :
    Thinning.reindexMono (C := Type) (Thinning.keep (Thinning.skip Thinning.nil)) ℕ
      ((PUnit.unit, a), b) = (PUnit.unit, b) := rfl

def double : ℕ ⟶ ℕ := ↾(fun x => 2 * x)

example (a b : ℕ) :
    reindex (C := Type) (m := 2) (n := 2) Fin.rev ℕ (lift 2 double ((PUnit.unit, a), b)) =
      ((PUnit.unit, 2 * b), 2 * a) := rfl

example : lift 2 double ≫ (reindexIso (C := Type) (Equiv.swap 0 1) ℕ).hom =
    (reindexIso (C := Type) (Equiv.swap 0 1) ℕ).hom ≫ lift 2 double :=
  lift_equivariant _ double

example {C : Type*} [Category C] [CartesianMonoidalCategory C] (X : C) :
    (reindexIso (Equiv.swap (0 : Fin 2) 1) X).hom ≫ (reindexIso (Equiv.swap (0 : Fin 2) 1) X).hom =
      𝟙 _ := by
  rw [reindexIso_hom, ← reindex_comp]
  convert reindex_id 2 X
  funext i
  simp

#guard (List.finRange 2).map (Thinning.keep (Thinning.skip (Thinning.keep Thinning.nil))).toFun =
  [0, 2]

end ValidateLiftFin

end LeanNCD
