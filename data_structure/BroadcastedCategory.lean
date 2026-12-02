/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.Weave
import Mathlib.CategoryTheory.Comma.Arrow

/-!
# The broadcasted category

`Broadcasted` is the seed morphism of the broadcasted category of *Weaves, Wires, and
Morphisms* (`deep_sections/3StrideBroadcasted_pure.tex`, Definition "Weaves and
Broadcasted Operations" and the listing `Broadcasted`). the diagram library's counterpart is
`Broadcasted` in `data_structure/BroadcastedCategory.py`.

The definition of WWM lists the degree $P$ as data, while its listing derives the degree
from the reindexings. A `Broadcasted` with no inputs has no reindexing, so its degree is
given by `backupDegree`, as the diagram library's `backup_degree` gives it.
-/

namespace LeanNCD

open CategoryTheory

/-- What an array holds, the diagram library's `Datatype` with its subclasses `Reals` and `Natural`. -/
inductive Datatype where
  | reals
  | natural (maxValue : Numeric)
  deriving DecidableEq, Repr

/-- A reindexing of WWM is a morphism $\eta_i : P \to Q_i$ of the indexing category, whose
domain and codomain are products of axes. The category of reindexings is Fin in general,
and `FinReindexing` in `data_structure/FinReindexing.lean` is its instance of this class.
The affine maps of the diagram library's stride category `StrideCategory[A]` are a special case, which
`affineToFin` sends into Fin. A `Broadcasted` reads only the domain and codomain of its
reindexings, so this class asks for those two alone. -/
class IndexingMorphism (S : Type) (A : outParam Type) where
  dom : S → List A
  cod : S → List A

/-- The products of axes that the objects of an indexing category stand for. -/
class AxesOfObject (I : Type) (A : outParam Type) where
  axes : I → List A

/-- Every morphism of a Mathlib category whose objects stand for products of axes can serve
as a reindexing. -/
instance {I A : Type} [Category I] [AxesOfObject I A] : IndexingMorphism (Arrow I) A where
  dom f := AxesOfObject.axes f.left
  cod f := AxesOfObject.axes f.right

/-- the diagram library's `Rearrangement` of `data_structure/ProductCategory.py` on axes: the
codomain reads, at each of its positions, the position of the domain named by `mapping`. -/
structure Rearrangement (A : Type) where
  mapping : List Nat
  dom : List A
  deriving DecidableEq, Repr

namespace Rearrangement

variable {A : Type}

/-- the diagram library's `Rearrangement.cod`, which applies the mapping to the domain. -/
def cod (r : Rearrangement A) : List A := r.mapping.filterMap (fun i => r.dom[i]?)

/-- the diagram library's `ProdObject.identity`. -/
def identity (P : List A) : Rearrangement A := ⟨List.range P.length, P⟩

instance : IndexingMorphism (Rearrangement A) A where
  dom := Rearrangement.dom
  cod := Rearrangement.cod

@[simp] lemma cod_identity (P : List A) : (identity P).cod = P := by
  simp only [cod, identity]
  induction P with
  | nil => simp
  | cons a P ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    simpa [Function.comp_def] using ih

@[simp] lemma dom_identity (P : List A) : (identity P).dom = P := rfl

end Rearrangement

/-- The broadcasted operation of WWM, the diagram library's `Broadcasted[B, A, O]`. `operator` is the
target operation, which the diagram library tags with an `Operator` so that broadcasts are not layered.
`inputWeaves` and `reindexings` are WWM's domain weaves $d_i$ and reindexings $\eta_i$,
and `outputWeaves` are the codomain weaves $c_j$. `backupDegree` is the degree of a
morphism with an empty domain, and is `none` for every other morphism. -/
structure Broadcasted (O B : Type) (A : Type) (S : Type) where
  operator : O
  inputWeaves : List (Weave B A) := []
  outputWeaves : List (Weave B A) := []
  reindexings : List S := []
  backupDegree : Option (List A) := none
  deriving DecidableEq, Repr

namespace Broadcasted

variable {O B A S : Type} [IndexingMorphism S A]

open IndexingMorphism

/-- the diagram library's `has_empty_domain`. -/
def hasEmptyDomain (b : Broadcasted O B A S) : Bool := b.inputWeaves.isEmpty

/-- the diagram library's `degree`: the backup degree where one is given, and otherwise the domain of
the reindexings, which `WellFormed` requires to agree. -/
def degree (b : Broadcasted O B A S) : List A :=
  match b.backupDegree with
  | some d => d
  | none => (b.reindexings.head?.map IndexingMorphism.dom).getD []

/-- the diagram library's `dom`: each input weave with the codomain of its reindexing imposed. -/
def dom (b : Broadcasted O B A S) : List (Array B A) :=
  List.zipWith (fun w r => w.imprintToDegree (cod r)) b.inputWeaves b.reindexings

/-- the diagram library's `cod`: each output weave with the degree imposed. -/
def cod (b : Broadcasted O B A S) : List (Array B A) :=
  b.outputWeaves.map (fun w => w.imprintToDegree b.degree)

/-- the diagram library's `__post_init__`. It rejects a count of reindexings that differs from the
count of input weaves, and a backup degree on a morphism with inputs. It gives a morphism
with an empty domain and no backup degree the empty one. -/
def template (b : Broadcasted O B A S) : Except String (Broadcasted O B A S) :=
  if b.inputWeaves.length ≠ b.reindexings.length then
    .error "The number of input weaves must match the number of reindexings."
  else if b.inputWeaves.isEmpty then
    .ok { b with backupDegree := some (b.backupDegree.getD []) }
  else if b.backupDegree.isSome then
    .error "backup_degree belongs to a Broadcasted with an empty domain alone."
  else
    .ok b

/-- The conditions under which WWM's definition holds of a `Broadcasted`. the diagram library checks the
first two in `__post_init__` and the third in `degree`, and leaves the last two to the
constructions. -/
structure WellFormed (b : Broadcasted O B A S) : Prop where
  length_reindexings : b.reindexings.length = b.inputWeaves.length
  backupDegree_isSome_iff : b.backupDegree.isSome ↔ b.inputWeaves = []
  dom_reindexing : ∀ r ∈ b.reindexings, IndexingMorphism.dom r = b.degree
  tiledCount_inputWeave :
    ∀ p ∈ b.inputWeaves.zip b.reindexings, p.1.tiledCount = (IndexingMorphism.cod p.2).length
  tiledCount_outputWeave : ∀ w ∈ b.outputWeaves, w.tiledCount = b.degree.length

section Lemmas

variable {b : Broadcasted O B A S}

lemma degree_of_backupDegree {d : List A} (h : b.backupDegree = some d) : b.degree = d := by
  simp [degree, h]

lemma degree_of_backupDegree_none (h : b.backupDegree = none) :
    b.degree = (b.reindexings.head?.map IndexingMorphism.dom).getD [] := by
  simp [degree, h]

omit [IndexingMorphism S A] in
lemma hasEmptyDomain_iff : b.hasEmptyDomain ↔ b.inputWeaves = [] := by
  simp [hasEmptyDomain]

/-- A well-formed morphism with an empty domain carries its degree as its backup degree. -/
lemma backupDegree_eq_degree_of_inputWeaves_eq_nil (hb : b.WellFormed)
    (h : b.inputWeaves = []) : b.backupDegree = some b.degree := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hb.backupDegree_isSome_iff.mpr h)
  rw [hd, degree_of_backupDegree hd]

/-- A well-formed morphism with inputs has no backup degree. -/
lemma backupDegree_eq_none_of_inputWeaves_ne_nil (hb : b.WellFormed)
    (h : b.inputWeaves ≠ []) : b.backupDegree = none := by
  cases hd : b.backupDegree with
  | none => rfl
  | some d =>
    exact absurd (hb.backupDegree_isSome_iff.mp (by simp [hd])) h

/-- The degree of a well-formed morphism with inputs is the domain of its first
reindexing. -/
lemma degree_eq_dom_head (hb : b.WellFormed) (h : b.inputWeaves ≠ []) :
    ∃ r ∈ b.reindexings, b.degree = IndexingMorphism.dom r := by
  have hlen := hb.length_reindexings
  cases hr : b.reindexings with
  | nil => exact absurd (List.length_eq_zero_iff.mp (by simpa [hr] using hlen.symm)) h
  | cons r rs =>
    refine ⟨r, by simp, ?_⟩
    rw [degree_of_backupDegree_none (backupDegree_eq_none_of_inputWeaves_ne_nil hb h), hr]
    rfl

/-- The degree of a well-formed morphism with inputs does not depend on the backup degree:
two well-formed morphisms with the same inputs and reindexings have the same degree. -/
lemma degree_eq_of_inputWeaves_ne_nil {b' : Broadcasted O B A S} (hb : b.WellFormed)
    (hb' : b'.WellFormed) (hin : b.inputWeaves = b'.inputWeaves)
    (hre : b.reindexings = b'.reindexings) (h : b.inputWeaves ≠ []) :
    b.degree = b'.degree := by
  rw [degree_of_backupDegree_none (backupDegree_eq_none_of_inputWeaves_ne_nil hb h),
    degree_of_backupDegree_none (backupDegree_eq_none_of_inputWeaves_ne_nil hb' (hin ▸ h)), hre]

/-- Every reindexing of a well-formed morphism has the degree as its domain. -/
lemma dom_eq_degree (hb : b.WellFormed) {r : S} (hr : r ∈ b.reindexings) :
    IndexingMorphism.dom r = b.degree :=
  hb.dom_reindexing r hr

@[simp] lemma length_dom (hb : b.WellFormed) : b.dom.length = b.inputWeaves.length := by
  simp [dom, hb.length_reindexings]

@[simp] lemma length_cod : b.cod.length = b.outputWeaves.length := by
  simp [cod]

/-- Each output weave of a well-formed morphism has exactly `degree.length` `TILED`
positions. -/
lemma tiledCount_outputWeave_eq (hb : b.WellFormed) {w : Weave B A} (hw : w ∈ b.outputWeaves) :
    w.tiledCount = b.degree.length :=
  hb.tiledCount_outputWeave w hw

/-- Each input weave of a well-formed morphism whose reindexings keep the length of a
product has exactly `degree.length` `TILED` positions. Without that condition an input
weave has as many `TILED` positions as the codomain of its reindexing. -/
lemma tiledCount_inputWeave_eq (hb : b.WellFormed)
    (hS : ∀ r ∈ b.reindexings, (IndexingMorphism.cod r).length = (IndexingMorphism.dom r).length)
    {p : Weave B A × S} (hp : p ∈ b.inputWeaves.zip b.reindexings) :
    p.1.tiledCount = b.degree.length := by
  have hr : p.2 ∈ b.reindexings := (List.of_mem_zip hp).2
  rw [hb.tiledCount_inputWeave p hp, hS p.2 hr, hb.dom_reindexing p.2 hr]

/-- The `TILED` positions of each codomain array hold the degree. -/
lemma selectDegree_cod (hb : b.WellFormed) {w : Weave B A} (hw : w ∈ b.outputWeaves) :
    w.selectDegree (w.imprintToDegree b.degree).shape = b.degree :=
  w.selectDegree_imprintToDegree _ (hb.tiledCount_outputWeave w hw)

/-- The `TILED` positions of each domain array hold the codomain of its reindexing. -/
lemma selectDegree_dom (hb : b.WellFormed) {p : Weave B A × S}
    (hp : p ∈ b.inputWeaves.zip b.reindexings) :
    p.1.selectDegree (p.1.imprintToDegree (IndexingMorphism.cod p.2)).shape =
      IndexingMorphism.cod p.2 :=
  p.1.selectDegree_imprintToDegree _ (hb.tiledCount_inputWeave p hp)

/-- Imposing on the weaves of arrays returns the arrays: a morphism whose input weaves are
`Weave.fromArrays xs` has the domain `xs`. -/
lemma dom_of_fromArrays (xs : List (Array B A)) (hin : b.inputWeaves = Weave.fromArrays xs)
    (hlen : b.reindexings.length = xs.length) : b.dom = xs := by
  simp only [dom, hin, Weave.fromArrays]
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases hr : b.reindexings with
    | nil => simp [hr] at hlen
    | cons r rs =>
      simp only [List.map_cons, List.zipWith_cons_cons, Weave.imprintToDegree_fromArray]
      congr 1
      exact ih (b := { b with reindexings := rs, inputWeaves := Weave.fromArrays xs }) rfl
        (by simp [hr] at hlen; simpa using hlen)

/-- A morphism whose output weaves are `Weave.fromArrays ys` has the codomain `ys`. -/
lemma cod_of_fromArrays (ys : List (Array B A)) (hout : b.outputWeaves = Weave.fromArrays ys) :
    b.cod = ys := by
  simp [cod, hout, Weave.fromArrays, Function.comp_def]

omit [IndexingMorphism S A] in
/-- `template` returns a morphism whose reindexings match its input weaves, and whose
backup degree is given exactly when its domain is empty. -/
lemma template_ok {b b' : Broadcasted O B A S} (h : b.template = .ok b') :
    b'.reindexings.length = b'.inputWeaves.length ∧
      (b'.backupDegree.isSome ↔ b'.inputWeaves = []) := by
  unfold template at h
  split_ifs at h with h₁ h₂ h₃ <;> cases h
  · exact ⟨(not_not.mp h₁).symm, by simp [List.isEmpty_iff.mp h₂]⟩
  · refine ⟨(not_not.mp h₁).symm, ?_⟩
    simp only [List.isEmpty_iff] at h₂
    simp [h₂, h₃]

end Lemmas

end Broadcasted

end LeanNCD
