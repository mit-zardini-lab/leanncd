/-
Written by Claude Fable 5.2, effort default, 2026-12-01.
-/
import advanced_axis_dynamics.GuardedAxis
import Mathlib.Data.Fin.VecNotation

/-!
# Checks of guarded axes

The checks follow the reads that produce a guarded axis: a causal mask, a sliding window, a
strided read of a compressed cache, a read whose form crosses both ends of its range, a
padded read and a pinned index. Each live set is computed from the affine form and compared
with the set the diagram library's reference lists. The checks then cover the laws of the
unit on a guarded array, the form a read pulls back, the form a fold leaves, and the
agreement of a mask of `-∞` with the guarded maximum and softmax.
-/

set_option linter.hashCommand false

namespace LeanNCD.ValidateGuardedAxis

open LeanNCD AffineGuard

/-- The live positions of an axis of `n` positions at position `q` of one guide. -/
def liveList (G : AffineGuard 1) (n : ℕ) (q : ℤ) : List ℕ :=
  ((List.finRange n).filter fun j : Fin n => decide (G.Live (fun _ => q) j)).map Fin.val

/-! ## The causal mask -/

example : (List.range 4).map (fun q => liveList causal 4 q) =
    [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3]] := by decide

def scores : Fin 4 → Fin 4 → ℤ :=
  ![![1, 9, 9, 9], ![2, 3, 9, 9], ![4, 5, 6, 9], ![7, 8, 1, 2]]

/-- The causal mask of a square of scores holds the unit above the diagonal. -/
example : (List.finRange 4).map (fun q => List.ofFn (causal.maskRows scores q)) =
    [[some 1, none, none, none], [some 2, some 3, none, none],
     [some 4, some 5, some 6, none], [some 7, some 8, some 1, some 2]] := by decide

/-- A sum over the causal axis skips the unit. -/
example : (List.finRange 4).map
    (fun q => (AssocPrimitive.sum ℤ).fold (List.ofFn (causal.maskRows scores q))) =
    [1, 5, 15, 18] := by decide

/-- The same sums, read from the interval `[0, q]`. -/
example (q : ℕ) (x : Fin 4 → ℤ) :
    (AssocPrimitive.sum ℤ).fold (List.ofFn (causal.mask (fun _ => (q : ℤ)) x)) =
      ((List.ofFn x).take (q + 1)).foldr (· + ·) 0 :=
  fold_causal _ q x

/-- A maximum over the causal axis is the maximum with `-∞` written above the diagonal. -/
example : (AssocPrimitive.max ℤ).fold
    (List.ofFn (causal.mask (fun _ => 1) (fun j => ((scores 1 j : ℤ) : WithBot ℤ)))) =
    ((3 : ℤ) : WithBot ℤ) := by decide

example : (List.ofFn (fun j : Fin 4 =>
      if causal.Live (fun _ => 1) j then ((scores 1 j : ℤ) : WithBot ℤ) else ⊥)).foldr
      max ⊥ = ((3 : ℤ) : WithBot ℤ) := by
  rw [max_mask_eq_guarded]
  decide

/-- An elementwise map fixes the unit. -/
example : List.ofFn (fun j => WithUnit.pointwise (· * 2) (causal.maskRows scores 1 j)) =
    [some 4, some 6, none, none] := by decide

/-- The interval the diagram library writes for a causal read is `[0, q]`. -/
example : causal.intervalLower (fun _ => 2) = 0 ∧ causal.intervalUpper 4 (fun _ => 2) = 2 := by
  decide

/-! ## The sliding window -/

/-- A window of three slots over eight tokens: an early query fills a prefix of its slots,
and every later query fills all three. -/
example : (List.range 8).map (fun q => liveList (window 8) 3 q) =
    [[0], [0, 1], [0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2]] := by
  decide

/-- The tokens the slots read are the last three, newest first. -/
example : (liveList (window 8) 3 5).map (fun j => 5 - (j : ℤ)) = [5, 4, 3] := by decide

/-- The forward window fills its last slots first. -/
example : (List.range 4).map (fun q => liveList (windowForward 3) 3 q) =
    [[2], [1, 2], [0, 1, 2], [0, 1, 2]] := by decide

/-- A window of 1024 slots, taken as an example of a realistic window size, over a
sequence of any length: the live slots of query `q` are `[0, min(q, 1023)]`. -/
example (x : ℕ) (q : ℤ) (hq : q < x) (j : Fin 1024) :
    (window x).Live (fun _ => q) j ↔ (j : ℤ) ≤ min q 1023 :=
  window_live_iff_le_min x 1024 q hq j

/-- Query 500 of that window fills its first 501 slots, and query 5000 fills all 1024. -/
example : (window 8192).Live (fun _ => 500) 500 ∧ ¬ (window 8192).Live (fun _ => 500) 501 ∧
    (window 8192).Live (fun _ => 5000) 1023 := by decide

example (v : Fin 1024 → ℤ) :
    (AssocPrimitive.sum ℤ).fold
        (List.ofFn ((window 8192).mask (fun _ => ((500 : ℕ) : ℤ)) v)) =
      ((List.ofFn v).take 501).foldr (· + ·) 0 :=
  fold_window _ 8192 500 (by decide) v

/-! ## The strided read of a compressed cache -/

/-- At ratio 2, query `q` reaches the first `(q + 1) / 2` entries. -/
example : (List.range 8).map (fun q => liveList (compressed 2) 4 q) =
    [[], [0], [0], [0, 1], [0, 1], [0, 1, 2], [0, 1, 2], [0, 1, 2, 3]] := by decide

example : (List.range 8).map (fun q => (liveList (compressed 2) 4 q).length) =
    (List.range 8).map (fun q => (q + 1) / 2) := by decide

/-- A query that reaches no entry sums to `0` and takes the maximum `-∞`. -/
example : (AssocPrimitive.sum ℤ).fold
    (List.ofFn ((compressed 2).mask (fun _ => 0) (![5, 6, 7, 8] : Fin 4 → ℤ))) = 0 := by decide

example : (AssocPrimitive.max ℤ).fold (List.ofFn ((compressed 2).mask (fun _ => 0)
    (fun j => (((![5, 6, 7, 8] : Fin 4 → ℤ) j : ℤ) : WithBot ℤ)))) = ⊥ := by decide

/-- The reading in which an empty fold returns the unit gives the unit there. -/
example : (AssocPrimitive.sum ℤ).foldAdjoined
    (List.ofFn ((compressed 2).mask (fun _ => 0) (![5, 6, 7, 8] : Fin 4 → ℤ))) =
    WithUnit.unit := by decide

/-! ## A form that crosses both ends -/

/-- The offsets of the queries read by group at ratio 2 over four groups, the form
`2 g - j + 2` on an axis of eight queries. The last group holds the last token alone. -/
def offsetReach : AffineGuard 1 := ⟨⟨fun _ => 2, -1, 2⟩, some 8⟩

example : (List.range 4).map (fun g => liveList offsetReach 2 g) =
    [[0, 1], [0, 1], [0, 1], [1]] := by decide

example : offsetReach.intervalLower (fun _ => 3) = 1 ∧
    offsetReach.intervalUpper 2 (fun _ => 3) = 1 := by decide

/-! ## A padded read and a pinned index -/

example : ((List.finRange 6).filter fun j : Fin 6 =>
    decide ((padded 1 4).Live Fin.elim0 j)).map Fin.val = [1, 2, 3, 4] := by decide

example : ((List.finRange 6).filter fun j : Fin 6 =>
    decide ((pinned 2).Live Fin.elim0 j)).map Fin.val = [2] := by decide

example : (AssocPrimitive.sum ℤ).fold
    (List.ofFn ((pinned 2).mask Fin.elim0 (![5, 6, 7, 8] : Fin 4 → ℤ))) = 7 := by decide

/-! ## A read of a guarded axis and a fold over one -/

/-- The entries `B`, live where `x - B ≥ 0`. -/
def entries : AffineGuard 1 := causal

/-- The block split `B = 2 P + u` of the entries into blocks of two. -/
def blockSplit : AffineForm 1 := ⟨fun _ => 2, 1, 0⟩

/-- The offsets `u`, guided by the query and the block, live where `x - 2 P - u ≥ 0`. -/
def offsets : AffineGuard 2 := entries.pullback blockSplit

example : offsets.guideStrides = ![1, -2] ∧ offsets.stride = -1 ∧ offsets.shift = 0 := by
  decide

example : offsets.Live ![5, 2] 1 ∧ ¬ offsets.Live ![4, 2] 1 ∧ offsets.Live ![4, 2] 0 := by
  decide

/-- The blocks a maximum over the offsets leaves, live where `x - 2 P ≥ 0`. -/
def blocks : AffineGuard 1 := offsets.afterFold 2

example : blocks.guideStrides = ![1] ∧ blocks.stride = -2 ∧ blocks.shift = 0 := by decide

/-- A block is live exactly when one of its offsets is. -/
example (x P : ℤ) : (∃ u : Fin 2, offsets.Live ![x, P] u) ↔ blocks.Live ![x] P := by
  have h := offsets.exists_live_iff_afterFold rfl (n := 2) (by decide) ![x, P]
  have h1 : Fin.init ![x, P] = ![x] := by
    funext k
    fin_cases k
    rfl
  rw [h1] at h
  exact h

/-- Where the blocks are dead, a sum over the offsets is `0`. -/
example (x : Fin 2 → ℤ) :
    (AssocPrimitive.sum ℤ).fold (List.ofFn (offsets.mask ![3, 2] x)) = 0 :=
  offsets.fold_mask_of_afterFold_dead rfl (by decide) _ ![3, 2] x (by decide)

/-- With an extent the form a fold leaves is live only where some position is, and the
converse fails. The axis `0 ≤ i + j < 3` of five positions has a live position at `i = 0`,
and the form at the most favourable position, `0 ≤ i + 4 < 3`, is dead there. -/
def bounded : AffineGuard 1 := ⟨⟨fun _ => 1, 1, 0⟩, some 3⟩

example : (∃ j : Fin 5, bounded.Live ![0] j) ∧ ¬ (bounded.afterFold 5).Live Fin.elim0 0 := by
  decide

/-! ## The softmax -/

/-- A stand-in for the exponential on integer scores, with values in the rationals. -/
def twoPow : ℕ → ℚ := fun s => 2 ^ s

def row : Fin 4 → ℕ := ![1, 0, 2, 3]

/-- The guarded softmax of query 1 holds values at the first two positions and the unit at
the others. -/
example : List.ofFn (guardedSoftmax twoPow (fun j : Fin 4 => causal.Live (fun _ => 1) j) row) =
    [some (2 / 3), some (1 / 3), none, none] := by
  rw [guardedSoftmax_eq_maskBy]
  decide +kernel

/-- The softmax of the scores masked with `-∞` holds `0` where the guarded form holds the
unit. -/
example (j : Fin 4) :
    WithUnit.fill 0 (guardedSoftmax twoPow (fun j : Fin 4 => causal.Live (fun _ => 1) j) row j) =
      maskedSoftmax twoPow (fun j : Fin 4 => causal.Live (fun _ => 1) j) row j :=
  softmax_mask_eq_guarded _ _ _ j

/-- A row with no live position: the denominator is `0`, and the masked softmax is `0` by
the convention `0 / 0 = 0`. -/
example (j : Fin 4) :
    maskedSoftmax twoPow (fun j : Fin 4 => (compressed 2).Live (fun _ => 0) j) row j = 0 :=
  maskedSoftmax_of_all_dead _ _ _ (by decide) j

/-! ## The guarded axis as an object -/

local instance : AxisSize Axis := ⟨fun a => a.localSize fun _ => 0⟩

def queries : Axis := Axis.ofSize 1 8
def slots : Axis := Axis.ofSize 2 3

/-- The slot axis `w|x` of the window. -/
def slotAxis : GuardedAxis Axis := ⟨slots, [queries], window 8⟩

example : (slotAxis.toSparseAxis fun _ => 1).activity = 2 := by decide
example : (slotAxis.toSparseAxis fun _ => 5).activity = 3 := by decide

#guard (List.finRange _).map (fun j => ((slotAxis.selection fun _ => 1).index j).val) = [0, 1]
#guard (List.finRange _).map (fun j => ((slotAxis.selection fun _ => 5).index j).val) = [0, 1, 2]

example (x : Fin 3 → ℤ) :
    (slotAxis.selection fun _ => 1).scatter ((slotAxis.selection fun _ => 1).gather x) =
      slotAxis.mask (fun _ => 1) x :=
  slotAxis.scatter_gather _ x

end LeanNCD.ValidateGuardedAxis

