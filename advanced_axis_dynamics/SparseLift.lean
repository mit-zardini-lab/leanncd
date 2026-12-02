/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import advanced_axis_dynamics.SparseAxis
import algebra.LiftFin
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Sparse execution of a lifted operation

A `TopK` that keeps `k` of `n` positions produces a `Selection n k`, an injection
`Fin k ↪ Fin n`, which is a morphism of Fin, the category of reindexings of
`data_structure/FinReindexing.lean`. Gathering the selected positions of a lift is the
reindexing morphism `reindex s.index` of `algebra/LiftFin.lean`, and `liftToFun_reindex`
shows that in `Type` it is `Selection.gather`. The selection and the sparse axis are models
chosen after the diagram library's vault notes *Sparse Axes* and *The Universal Unit*, and the paper has no
definition of either.

A lift is natural in the reindexings (`lift_reindex`), and the soundness of sparse execution
is a corollary of that naturality. `experts_reindex` states the naturality for the experts of
a mixture: the weights of the `n` experts are lifted over the expert axis, the token is shared
by every expert, and running all `n` experts and reindexing the outputs equals reindexing the
weights and running the remaining experts. `sparse_experts_sound` and `sparse_lift_sound`
specialize `experts_reindex` and `lift_reindex` to the index of a selection. They use no
property of the selection, and hold for every reindexing `Fin k → Fin n`.
`sparse_experts_sound_type` reads the square in `Type`, where its sparse side is
`Consumer.perPosition` of `advanced_axis_dynamics/SparseAxis.lean`.

In a semicartesian category an expert may be stochastic, and only the thinnings, the
strictly increasing reindexings, act on a lift. `Thinning.ofStrictMono` turns a strictly
increasing function into a thinning with that function. `sparse_lift_sound_thinning`
restates `Thinning.lift_reindexMono`, and `sparse_lift_sound_strictMono` applies it to a
selection whose index is strictly increasing.

The gather goes from the dense axis to the sparse one. The scatter goes back, and it is
not a reindexing: an inactive position has no entry to read, so it needs the universal
unit, as `Selection.scatter_gather` states.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The weights of `n` experts beside one shared token, as `n` pairs of a weight and the
token: position `i` of $[W; n] \otimes X \to [W \otimes X; n]$ is $\pi_i \triangleright X$.
The token is copied once for each expert. -/
def zipBroadcast (n : ℕ) (W X : C) :
    (liftFunctor C n).obj W ⊗ X ⟶ (liftFunctor C n).obj (W ⊗ X) :=
  liftTuple n (fun i => liftProj n W i ▷ X)

/-- Position `i` of `zipBroadcast` is the projection to position `i` of the weights, beside
the token. -/
@[reassoc (attr := simp)]
lemma zipBroadcast_liftProj (n : ℕ) (W X : C) (i : Fin n) :
    zipBroadcast n W X ≫ liftProj n (W ⊗ X) i = liftProj n W i ▷ X :=
  liftTuple_liftProj _ _ _

/-- The naturality of the lift of the experts of a mixture in a reindexing. Running every
expert and then reindexing the outputs equals reindexing the weights and running the experts
that remain. It holds for every function `φ : Fin k → Fin n`, since every morphism of a
cartesian category is deterministic. -/
theorem experts_reindex {k n : ℕ} (φ : Fin k → Fin n) {W X Y : C} (f : W ⊗ X ⟶ Y) :
    zipBroadcast n W X ≫ lift n f ≫ reindex φ Y =
      (reindex φ W ▷ X) ≫ zipBroadcast k W X ≫ lift k f :=
  liftHom_ext k fun j => by
    simp only [Category.assoc, reindex_liftProj, lift_liftProj, zipBroadcast_liftProj_assoc]
    rw [← comp_whiskerRight_assoc, reindex_liftProj]

/-- The soundness of sparse execution for a mixture of experts, a corollary of
`experts_reindex` at the index of the selection. The expert `i` is the operation `f` with the
weights at position `i` of the expert axis. Running the `n` experts on the token and
gathering the outputs of the `k` selected experts equals gathering the weights of the
selected experts and running only those `k`. The proof uses no property of the selection,
so the statement holds for every reindexing. -/
theorem sparse_experts_sound {k n : ℕ} (s : Selection n k) {W X Y : C} (f : W ⊗ X ⟶ Y) :
    zipBroadcast n W X ≫ lift n f ≫ reindex s.index Y =
      (reindex s.index W ▷ X) ≫ zipBroadcast k W X ≫ lift k f :=
  experts_reindex s.index f

/-- A lifted operation on an axis whose every position has its own input, such as the
tokens of a sequence a selection reads, commutes with the gather of a selection. It is
`lift_reindex` at the index of the selection, and uses no property of the selection. -/
theorem sparse_lift_sound {k n : ℕ} (s : Selection n k) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ reindex s.index Y = reindex s.index X ≫ lift k f :=
  lift_reindex s.index f

end Cartesian

namespace Thinning

/-- The thinning whose function is the strictly increasing function `f`. At each step it
keeps the last position of the codomain when `f` sends the last position of the domain
there, and skips it otherwise. -/
def ofStrictMono : {m n : ℕ} → (f : Fin m → Fin n) → StrictMono f → Thinning m n
  | 0, 0, _, _ => nil
  | _ + 1, 0, f, _ => (f 0).elim0
  | 0, _ + 1, _, _ => skip (ofStrictMono Fin.elim0 fun a => a.elim0)
  | m + 1, n + 1, f, hf =>
    if h : f (Fin.last m) = Fin.last n then
      keep (ofStrictMono
        (fun i => (f i.castSucc).castPred (h ▸ (hf (Fin.castSucc_lt_last i)).ne))
        fun _ _ hij => Fin.castPred_lt_castPred_iff.2 (hf (Fin.castSucc_lt_castSucc_iff.2 hij)))
    else
      skip (ofStrictMono
        (fun i => (f i).castPred fun hi => h (le_antisymm (Fin.le_last _)
          (hi ▸ hf.monotone (Fin.le_last i))))
        fun _ _ hij => Fin.castPred_lt_castPred_iff.2 (hf hij))

/-- The function of `ofStrictMono f hf` is `f`. Applied to the index of a selection, it
states that a selection whose index is strictly increasing is a thinning with the same
function. -/
theorem toFun_ofStrictMono : {m n : ℕ} → (f : Fin m → Fin n) → (hf : StrictMono f) →
    (ofStrictMono f hf).toFun = f
  | 0, 0, _, _ => funext fun i => i.elim0
  | _ + 1, 0, f, _ => (f 0).elim0
  | 0, _ + 1, _, _ => funext fun i => i.elim0
  | m + 1, n + 1, f, hf => by
    funext i
    unfold ofStrictMono
    split_ifs with h
    · induction i using Fin.lastCases with
      | last => simp [toFun, h]
      | cast j =>
        simp only [toFun, Fin.lastCases_castSucc]
        exact (congrArg Fin.castSucc (congrFun (toFun_ofStrictMono _ _) j)).trans
          (Fin.castSucc_castPred _ _)
    · exact (congrArg Fin.castSucc (congrFun (toFun_ofStrictMono _ _) i)).trans
        (Fin.castSucc_castPred _ _)

end Thinning

section Semicartesian

variable {C : Type u} [Category.{v} C] [SemiCartesianMonoidalCategory C]

/-- The naturality of a lift in a thinning, restated from `Thinning.lift_reindexMono`. It
holds in a semicartesian category, where an operation may be stochastic, because a thinning
acts on a lift by deletion alone. `sparse_lift_sound_strictMono` applies it to a selection. -/
theorem sparse_lift_sound_thinning {k n : ℕ} (t : Thinning k n) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ Thinning.reindexMono t Y = Thinning.reindexMono t X ≫ lift k f :=
  Thinning.lift_reindexMono t f

/-- The soundness of sparse execution in a semicartesian category for a selection whose index
is strictly increasing. Such a selection is the thinning `Thinning.ofStrictMono s.index hs`,
and the lift commutes with its reindexing. The selection of `topK` lists its entries in
decreasing order of score (`Selection.topK_antitone`), so its index is in general a
permutation followed by a thinning. A permutation needs the symmetry, and
`injectiveReindexing` of `algebra/SymmetricActionLift.lean` gives the action of every
injection in a semicartesian symmetric category. No theorem of this file applies that action
to the selection of `topK`. -/
theorem sparse_lift_sound_strictMono {k n : ℕ} (s : Selection n k) (hs : StrictMono s.index)
    {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ Thinning.reindexMono (Thinning.ofStrictMono s.index hs) Y =
      Thinning.reindexMono (Thinning.ofStrictMono s.index hs) X ≫ lift k f :=
  Thinning.lift_reindexMono _ f

end Semicartesian

section Types

/-- The positions of a lift in `Type` as a function on `Fin n`. -/
def liftToFun (n : ℕ) (X : Type u) (x : (liftFunctor (Type u) n).obj X) : Fin n → X :=
  fun i => liftProj n X i x

/-- The lift in `Type` holding the value `x i` at the position `i`. -/
def liftOfFun (n : ℕ) {X : Type u} (x : Fin n → X) : (liftFunctor (Type u) n).obj X :=
  liftTuple n (fun i => homOfElement (x i)) PUnit.unit

/-- Reading the positions of `liftOfFun n x` gives back `x`. -/
@[simp] theorem liftToFun_liftOfFun (n : ℕ) {X : Type u} (x : Fin n → X) :
    liftToFun n X (liftOfFun n x) = x := by
  funext i
  exact congrArg (fun g => g PUnit.unit) (liftTuple_liftProj n (fun i => homOfElement (x i)) i)

/-- In `Type` the reindexing of a selection is its gather. -/
theorem liftToFun_reindex {k n : ℕ} (s : Selection n k) (X : Type u)
    (x : (liftFunctor (Type u) n).obj X) :
    liftToFun k X (reindex s.index X x) = s.gather (liftToFun n X x) := by
  funext j
  exact congrArg (fun g => g x) (reindex_liftProj s.index X j)

/-- In `Type` the lift of a function acts on every position. -/
theorem liftToFun_lift (n : ℕ) {X Y : Type u} (f : X ⟶ Y)
    (x : (liftFunctor (Type u) n).obj X) :
    liftToFun n Y (lift n f x) = fun i => f (liftToFun n X x i) := by
  funext i
  exact congrArg (fun g => g x) (lift_liftProj n f i)

/-- The dense side of `sparse_experts_sound` in `Type`, which runs every expert and gathers,
equals the per-position consumer of `advanced_axis_dynamics/SparseAxis.lean`, whose entry `j`
runs the expert `s.index j` on the token. -/
theorem sparse_experts_sound_type {k n : ℕ} (s : Selection n k) {W X Y : Type u}
    (f : W ⊗ X ⟶ Y) (w : (liftFunctor (Type u) n).obj W) (x : X) :
    liftToFun k Y ((zipBroadcast n W X ≫ lift n f ≫ reindex s.index Y) (w, x)) =
      (Consumer.perPosition (fun i (x : X) => f (liftToFun n W w i, x))).run s
        (fun _ => x) := by
  funext j
  exact congrArg (fun g => g (w, x)) (by
    simp only [Category.assoc, reindex_liftProj, lift_liftProj, zipBroadcast_liftProj_assoc] :
      (zipBroadcast n W X ≫ lift n f ≫ reindex s.index Y) ≫ liftProj k Y j =
        (liftProj n W (s.index j) ▷ X) ≫ f)

end Types

end LeanNCD
