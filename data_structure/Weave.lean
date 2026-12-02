/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.Array
import Mathlib.Data.List.Basic

/-!
# Weaves

A weave of *Weaves, Wires, and Morphisms* tags each position of an array as part of the
target or as tiled (`deep_sections/3StrideBroadcasted_pure.tex`, Definition "Weaves and
Broadcasted Operations", and the listing `Weave` beside it). the diagram library's counterpart is
`Weave` in `data_structure/BroadcastedCategory.py`, whose `_shape` holds an axis or
`WeaveMode.TILED` at each position.
-/

namespace LeanNCD

/-- One position of a weave: an axis of the target, or the diagram library's `WeaveMode.TILED`. -/
inductive WeaveEntry (A : Type) where
  | axis (a : A)
  | tiled
  deriving DecidableEq, Repr

namespace WeaveEntry

variable {A : Type}

/-- Whether the position is `WeaveMode.TILED`. -/
@[simp] def isTiled : WeaveEntry A → Bool
  | axis _ => false
  | tiled => true

/-- The axis of a target position. -/
@[simp] def toAxis? : WeaveEntry A → Option A
  | axis a => some a
  | tiled => none

end WeaveEntry

/-- A weave of WWM, the diagram library's `Weave[B, A]`: a datatype and a shape whose entries are an
axis or `TILED`. -/
structure Weave (B : Type) (A : Type := Axis) where
  datatype : B
  shape : List (WeaveEntry A)
  deriving DecidableEq, Repr

namespace Weave

variable {B B₂ A T : Type}

/-- The entries of `xs` at the positions where `keep` holds, read in parallel with the
shape of a weave. the diagram library's `select_degree` and `select_target` are its two cases. -/
def selectBy (keep : WeaveEntry A → Bool) : List (WeaveEntry A) → List T → List T
  | e :: es, x :: xs => if keep e then x :: selectBy keep es xs else selectBy keep es xs
  | _, _ => []

/-- The shape with each `TILED` position filled from `tilings`, in order, and each axis
kept. the diagram library's `imprint_to_degree` fails when `tilings` is too short. This total version
drops the unfilled positions, and every lemma below assumes the lengths agree. -/
def fillTiled : List (WeaveEntry A) → List A → List A
  | [], _ => []
  | .axis a :: rest, tilings => a :: fillTiled rest tilings
  | .tiled :: rest, t :: tilings => t :: fillTiled rest tilings
  | .tiled :: rest, [] => fillTiled rest []

/-- The shape with each axis position replaced from `axes`, in order, and each `TILED`
position kept. -/
def replaceAxes {A₂ : Type} : List (WeaveEntry A) → List A₂ → List (WeaveEntry A₂)
  | [], _ => []
  | .tiled :: rest, axes => .tiled :: replaceAxes rest axes
  | .axis _ :: rest, a :: axes => .axis a :: replaceAxes rest axes
  | .axis _ :: rest, [] => replaceAxes rest []

/-- The number of `TILED` positions, which WWM writes $F_w$. -/
def tiledCount (w : Weave B A) : Nat := w.shape.countP WeaveEntry.isTiled

/-- The array the underlying operation receives, the diagram library's `Weave.target`. -/
def target (w : Weave B A) : Array B A := ⟨w.datatype, w.shape.filterMap WeaveEntry.toAxis?⟩

/-- the diagram library's `select_degree`: the entries of `xs` at the `TILED` positions. -/
def selectDegree (w : Weave B A) (xs : List T) : List T := selectBy WeaveEntry.isTiled w.shape xs

/-- the diagram library's `select_target`: the entries of `xs` at the target positions. -/
def selectTarget (w : Weave B A) (xs : List T) : List T :=
  selectBy (fun e => !e.isTiled) w.shape xs

/-- the diagram library's `target_idx`: the positions of the target. -/
def targetIdx (w : Weave B A) : List Nat := w.selectTarget (List.range w.shape.length)

/-- the diagram library's `imprint_to_degree`, which the listing of WWM calls `impose`: the array with the
`TILED` positions filled by the degree. -/
def imprintToDegree (w : Weave B A) (degree : List A) : Array B A :=
  ⟨w.datatype, fillTiled w.shape degree⟩

/-- WWM's name for `imprintToDegree`. -/
abbrev impose (w : Weave B A) (degree : List A) : Array B A := w.imprintToDegree degree

/-- the diagram library's `imprint_target`: the weave with its target replaced by `newTarget`. -/
def imprintTarget {A₂ : Type} (w : Weave B A) (newTarget : Array B₂ A₂) : Weave B₂ A₂ :=
  ⟨newTarget.datatype, replaceAxes w.shape newTarget.shape⟩

/-- the diagram library's `Weave.from_arrays` for one array: every position is a target position. -/
def fromArray (x : Array B A) : Weave B A := ⟨x.datatype, x.shape.map .axis⟩

/-- the diagram library's `Weave.from_arrays`. -/
def fromArrays (xs : List (Array B A)) : List (Weave B A) := xs.map fromArray

/-- WWM's back remapping $\beta_w$ followed by the front one $\alpha_w$, as the diagram library's
`rearrangement` builds it: the index, into the list of the degree followed by the target,
that each position of the woven shape reads. `degreeSeen` and `targetSeen` count the
positions of each kind already passed. -/
def rearrangementMappingFrom (degreeSize : Nat) :
    List (WeaveEntry A) → Nat → Nat → List Nat
  | [], _, _ => []
  | .tiled :: rest, degreeSeen, targetSeen =>
      degreeSeen :: rearrangementMappingFrom degreeSize rest (degreeSeen + 1) targetSeen
  | .axis _ :: rest, degreeSeen, targetSeen =>
      (degreeSize + targetSeen) ::
        rearrangementMappingFrom degreeSize rest degreeSeen (targetSeen + 1)

/-- the diagram library's `Weave.rearrangement(degree).mapping`. -/
def rearrangementMapping (w : Weave B A) : List Nat :=
  rearrangementMappingFrom w.tiledCount w.shape 0 0

section Lemmas

@[simp] lemma tiledCount_mk (b : B) (s : List (WeaveEntry A)) :
    (Weave.mk b s).tiledCount = s.countP WeaveEntry.isTiled := rfl

lemma tiledCount_add_length_target (w : Weave B A) :
    w.tiledCount + w.target.shape.length = w.shape.length := by
  obtain ⟨b, s⟩ := w
  simp only [tiledCount, target]
  induction s with
  | nil => simp
  | cons e es ih =>
    cases e <;> simp [List.countP_cons, List.filterMap_cons] at ih ⊢ <;> omega

@[simp] lemma tiledCount_fromArray (x : Array B A) : (fromArray x).tiledCount = 0 := by
  simp [fromArray, tiledCount, List.countP_map, Function.comp_def, WeaveEntry.isTiled]

@[simp] lemma target_fromArray (x : Array B A) : (fromArray x).target = x := by
  obtain ⟨b, s⟩ := x
  simp only [fromArray, target, Array.mk.injEq, true_and]
  induction s with
  | nil => rfl
  | cons a as ih => simp [WeaveEntry.toAxis?, ih]

lemma fillTiled_map_axis (s : List A) (d : List A) : fillTiled (s.map .axis) d = s := by
  induction s with
  | nil => rfl
  | cons a as ih => simp [fillTiled, ih]

/-- Imposing any degree on the weave of an array returns the array, since that weave has
no `TILED` position. -/
@[simp] lemma imprintToDegree_fromArray (x : Array B A) (d : List A) :
    (fromArray x).imprintToDegree d = x := by
  simp [imprintToDegree, fromArray, fillTiled_map_axis]

lemma length_fillTiled (s : List (WeaveEntry A)) (d : List A)
    (h : s.countP WeaveEntry.isTiled = d.length) : (fillTiled s d).length = s.length := by
  induction s generalizing d with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | axis a => simp_all [fillTiled, WeaveEntry.isTiled]
    | tiled =>
      cases d with
      | nil => simp [List.countP_cons, WeaveEntry.isTiled] at h
      | cons t ts => simp_all [fillTiled, List.countP_cons, WeaveEntry.isTiled]

lemma selectBy_tiled_fillTiled (s : List (WeaveEntry A)) (d : List A)
    (h : s.countP WeaveEntry.isTiled = d.length) :
    selectBy WeaveEntry.isTiled s (fillTiled s d) = d := by
  induction s generalizing d with
  | nil => cases d <;> simp_all [selectBy]
  | cons e es ih =>
    cases e with
    | axis a => simp_all [fillTiled, selectBy, WeaveEntry.isTiled]
    | tiled =>
      cases d with
      | nil => simp [List.countP_cons, WeaveEntry.isTiled] at h
      | cons t ts => simp_all [fillTiled, selectBy, List.countP_cons, WeaveEntry.isTiled]

lemma selectBy_target_fillTiled (s : List (WeaveEntry A)) (d : List A)
    (h : s.countP WeaveEntry.isTiled = d.length) :
    selectBy (fun e => !e.isTiled) s (fillTiled s d) = s.filterMap WeaveEntry.toAxis? := by
  induction s generalizing d with
  | nil => simp [selectBy]
  | cons e es ih =>
    cases e with
    | axis a =>
      simp_all [fillTiled, selectBy]
    | tiled =>
      cases d with
      | nil => simp [List.countP_cons, WeaveEntry.isTiled] at h
      | cons t ts =>
        simp_all [fillTiled, selectBy, List.countP_cons, List.filterMap_cons]

/-- Imposing a degree of the right length keeps the number of positions. -/
lemma length_imprintToDegree (w : Weave B A) (d : List A) (h : w.tiledCount = d.length) :
    (w.imprintToDegree d).shape.length = w.shape.length :=
  length_fillTiled w.shape d h

/-- The `TILED` positions of an imposed weave hold the degree, in order. -/
lemma selectDegree_imprintToDegree (w : Weave B A) (d : List A) (h : w.tiledCount = d.length) :
    w.selectDegree (w.imprintToDegree d).shape = d :=
  selectBy_tiled_fillTiled w.shape d h

/-- The target positions of an imposed weave hold the target of the weave. -/
lemma selectTarget_imprintToDegree (w : Weave B A) (d : List A) (h : w.tiledCount = d.length) :
    w.selectTarget (w.imprintToDegree d).shape = w.target.shape :=
  selectBy_target_fillTiled w.shape d h

lemma replaceAxes_filterMap (s : List (WeaveEntry A)) :
    replaceAxes s (s.filterMap WeaveEntry.toAxis?) = s := by
  induction s with
  | nil => rfl
  | cons e es ih => cases e <;> simp [replaceAxes, List.filterMap_cons, ih]

/-- Replacing the target of a weave by its own target returns the weave. -/
@[simp] lemma imprintTarget_target (w : Weave B A) : w.imprintTarget w.target = w := by
  obtain ⟨b, s⟩ := w
  simp [imprintTarget, target, replaceAxes_filterMap]

lemma countP_replaceAxes {A₂ : Type} (s : List (WeaveEntry A)) (axes : List A₂) :
    (replaceAxes s axes).countP WeaveEntry.isTiled = s.countP WeaveEntry.isTiled := by
  induction s generalizing axes with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | tiled => simp [replaceAxes, List.countP_cons, WeaveEntry.isTiled, ih]
    | axis a =>
      cases axes <;> simp [replaceAxes, WeaveEntry.isTiled, ih]

/-- Replacing the target keeps the number of `TILED` positions. -/
@[simp] lemma tiledCount_imprintTarget {A₂ : Type} (w : Weave B A) (x : Array B₂ A₂) :
    (w.imprintTarget x).tiledCount = w.tiledCount :=
  countP_replaceAxes w.shape x.shape

lemma rearrangementMappingFrom_spec (s : List (WeaveEntry A)) (D Tg : List A)
    (degreeSeen targetSeen : Nat)
    (hD : D.length = degreeSeen + s.countP WeaveEntry.isTiled)
    (hT : Tg.length = targetSeen + (s.filterMap WeaveEntry.toAxis?).length)
    (hTg : Tg.drop targetSeen = s.filterMap WeaveEntry.toAxis?) :
    (rearrangementMappingFrom D.length s degreeSeen targetSeen).map
        (fun i => (D ++ Tg)[i]?) =
      (fillTiled s (D.drop degreeSeen)).map some := by
  induction s generalizing degreeSeen targetSeen with
  | nil => simp [rearrangementMappingFrom, fillTiled]
  | cons e es ih =>
    cases e with
    | tiled =>
      simp only [List.countP_cons, WeaveEntry.isTiled, ite_true] at hD
      simp only [List.filterMap_cons, WeaveEntry.toAxis?] at hT hTg
      have hlt : degreeSeen < D.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      simp only [rearrangementMappingFrom, fillTiled, List.map_cons]
      rw [ih (degreeSeen + 1) targetSeen (by omega) hT hTg]
      simp [List.getElem?_append_left hlt]
    | axis a =>
      simp only [List.countP_cons, WeaveEntry.isTiled] at hD
      simp only [List.filterMap_cons, WeaveEntry.toAxis?, List.length_cons] at hT hTg
      have hlt : targetSeen < Tg.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.cons.injEq] at hTg
      simp only [rearrangementMappingFrom, fillTiled, List.map_cons]
      rw [ih degreeSeen (targetSeen + 1) (by simpa using hD) (by omega) hTg.2]
      simp [hlt, hTg.1]

/-- The woven shape is the degree followed by the target, read through
`rearrangementMapping`. This lemma is the statement of WWM that a weave encodes the
symmetric map $\sigma_w$. -/
lemma imprintToDegree_eq_rearrangement (w : Weave B A) (d : List A)
    (h : w.tiledCount = d.length) :
    w.rearrangementMapping.map (fun i => (d ++ w.target.shape)[i]?) =
      (w.imprintToDegree d).shape.map some := by
  have := rearrangementMappingFrom_spec w.shape d w.target.shape 0 0
    (by simp [← h, tiledCount]) (by simp [target]) (by simp [target])
  simpa [rearrangementMapping, imprintToDegree, h] using this

end Lemmas

end Weave

end LeanNCD
