/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import algebra.Lift
import para.registries.StandardLevels

/-!
# The lift of each standard level, inner or outer

*Models are Morphisms* (the paper) sets up the category of deep
learning models as $[\mathbf{BS}^{\mathrm{det}}; \mathcal{I}] \boxtimes
[\mathbf{BS} \boxtimes \mathbf{BS}^{\mathrm{det}}; \mathcal{I}]$. A broadcast written on the
user-facing diagram lifts the seeds and the main chain, which is the inner broadcast, and
leaves the parameters unchanged, which is the outer broadcast. the diagram library's counterpart is
`para/registries/object_lift.py`. Its `lift_tape_seed_over_axes` lifts the array of a seed
of an inner slot, and follows the grab of an outer slot, `Para.OuterTapeSlot`, with a
repeat along the lifted axes.

`Level.slotKind` records which kind each level is. `levelLift n` is the lift of each
level over an axis of size `n`: the identity on the parameters and `liftFunctor` on the
seeds and the main chain. `copyLift P n` is the repeat $P \to [P; n]$ of a cartesian
category, the $n$-fold diagonal, which the paper calls the copy that the duplicated grabs
become.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

/-- The kind of a tape slot, as the diagram library's `Para.TapeSlot` and `Para.OuterTapeSlot` record it.
A seed of an inner slot reads one array for every index of a broadcast. A seed of an outer
slot reads one array however many axes the expression is broadcast over. -/
inductive SlotKind
  | inner
  | outer
  deriving DecidableEq, Repr

/-- The kind of the slots each standard level holds. The parameters are outer, and the
seeds and the main chain are inner. -/
def Level.slotKind : Level → SlotKind
  | .parameters => .outer
  | .seeds => .inner
  | .main => .inner

/-- Every level other than the parameters holds inner slots. -/
theorem Level.slotKind_eq_inner {l : Level} (hl : l ≠ .parameters) : l.slotKind = .inner := by
  cases l <;> simp_all [Level.slotKind]

section LevelLift

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]
variable {Det : Type u} [Category.{v} Det] [MonoidalCategory Det]

/-- The lift of each level over an axis of size `n`, the outer broadcast of
the paper. The parameters are left unchanged, and the seeds and
the main chain are lifted. -/
def levelLift (n : Nat) : ∀ l, levelChains M Det l ⥤ levelChains M Det l
  | .parameters => 𝟭 Det
  | .seeds => liftFunctor M n
  | .main => liftFunctor Det n

variable [BraidedCategory M] [BraidedCategory Det]

/-- The lift of each level is strong monoidal. -/
instance levelLiftMonoidal (n : Nat) : ∀ l, (levelLift (M := M) (Det := Det) n l).Monoidal
  | .parameters => inferInstanceAs (𝟭 Det).Monoidal
  | .seeds => inferInstanceAs (liftFunctor M n).Monoidal
  | .main => inferInstanceAs (liftFunctor Det n).Monoidal

variable (ι : Det ⥤ M) [ι.Monoidal]

/-- The inclusion `ι` commutes with the lift over an axis of size `n` on objects, as the
inclusion of the deterministic subcategory does. -/
def InclusionLiftCommutes (n : Nat) : Prop :=
  ∀ P : Det, ι.obj ((liftFunctor Det n).obj P) = (liftFunctor M n).obj (ι.obj P)

variable {ι}

omit [BraidedCategory M] [BraidedCategory Det] [ι.Monoidal] in
/-- The functor of a lifted level into `M` commutes with the lift, when `ι` does. -/
theorem levelFunctor_levelLift {n : Nat} (hι : InclusionLiftCommutes ι n) :
    ∀ (l : Level), l ≠ .parameters → ∀ P : levelChains M Det l,
      (levelFunctor ι l).obj ((levelLift n l).obj P) =
        (liftFunctor M n).obj ((levelFunctor ι l).obj P)
  | .parameters, h, _ => absurd rfl h
  | .seeds, _, _ => rfl
  | .main, _, P => hι P

end LevelLift

section Copy

variable {Det : Type u} [Category.{v} Det] [CartesianMonoidalCategory Det]

open CartesianMonoidalCategory

/-- The copy $P \to [P; n]$ of a cartesian category, the diagonal into the `n`-fold
product. the diagram library writes it as `repeat_along` in `para/registries/object_lift.py`, the repeat
$\Delta_x$ that follows the grab of an outer slot lifted over `x`. -/
def copyLift (P : Det) : ∀ n, P ⟶ (liftFunctor Det n).obj P
  | 0 => toUnit P
  | n + 1 => CartesianMonoidalCategory.lift (copyLift P n) (𝟙 P)

/-- The copy is natural in every morphism of a cartesian category:
$f \mathbin{;} \Delta_n = \Delta_n \mathbin{;} [f; n]$. In a Markov category the same
equation for $n = 2$ is the definition of a deterministic morphism, so the copy is natural
in the deterministic morphisms alone. The parameters are held in
$\mathbf{BS}^{\mathrm{det}}$ for this reason. -/
theorem copyLift_natural {P Q : Det} (f : P ⟶ Q) :
    ∀ n, f ≫ copyLift Q n = copyLift P n ≫ LeanNCD.lift n f
  | 0 => by
      change f ≫ toUnit Q = toUnit P ≫ 𝟙 _
      simp
  | n + 1 => by
      change f ≫ CartesianMonoidalCategory.lift (copyLift Q n) (𝟙 Q) =
        CartesianMonoidalCategory.lift (copyLift P n) (𝟙 P) ≫ (LeanNCD.lift n f ⊗ₘ f)
      rw [comp_lift, lift_map, copyLift_natural f n]
      simp

/-- The copy into one copy is the inverse of the left unitor. -/
theorem copyLift_one (P : Det) : copyLift P 1 = (λ_ P).inv := by
  change CartesianMonoidalCategory.lift (toUnit P) (𝟙 P) = _
  ext; simp

end Copy

end LeanNCD
