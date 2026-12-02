/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.BroadcastedCategory
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Fin as the category of reindexings

The indexing category of *Weaves, Wires, and Morphisms*
(`deep_sections/3StrideBroadcasted_pure.tex`, Definition "Indexing Category") has finite,
totally ordered objects whose morphisms are determined by their action on elements. The
user ruled on 2026-11-25 that the general category of reindexings is Fin. Its objects are
the sizes `n`, and its morphisms from `m` to `n` are the functions `Fin m → Fin n`. the diagram library
takes its reindexings from the stride category `StrideCategory[A]` of
`data_structure/StrideCategory.py`, whose affine maps on one axis are the special case
`affineToFin` below.

`FinCat` is the category on one axis. `Shape A size` is the category on products of axes,
whose elements are the tuples of indices. `Shape.flatten` reads it inside `FinCat` by
numbering the tuples in mixed radix, and is full and faithful.
-/

namespace LeanNCD

open CategoryTheory

/-- An object of Fin, the category of reindexings: a finite size `n`, standing for the
ordered set `Fin n`. -/
@[ext]
structure FinCat where
  n : ℕ
  deriving DecidableEq, Repr

namespace FinCat

/-- The category Fin. A morphism from `m` to `n` is a function `Fin m → Fin n`, read as
WWM's action of a reindexing on elements. Composition is diagrammatic, `f ≫ g = g ∘ f`. -/
instance : SmallCategory FinCat where
  Hom m n := Fin m.n → Fin n.n
  id _ := id
  comp f g := g ∘ f

/-- A function `Fin m → Fin n` as a morphism of Fin. -/
def ofFun {m n : ℕ} (f : Fin m → Fin n) : (⟨m⟩ : FinCat) ⟶ ⟨n⟩ := f

@[simp] lemma id_apply (m : FinCat) (i : Fin m.n) : (𝟙 m : Fin m.n → Fin m.n) i = i := rfl

@[simp] lemma comp_apply {l m n : FinCat} (f : l ⟶ m) (g : m ⟶ n) (i : Fin l.n) :
    (f ≫ g : Fin l.n → Fin n.n) i = g (f i) := rfl

@[ext] lemma hom_ext {m n : FinCat} {f g : m ⟶ n}
    (h : ∀ i, (f : Fin m.n → Fin n.n) i = g i) : f = g := funext h

/-- An object of Fin is a single axis whose size is the object. -/
instance : AxesOfObject FinCat ℕ where
  axes m := [m.n]

/-- The embedding of Fin into Mathlib's standard skeleton of finite types. -/
def toSkeleton : FinCat ⥤ FintypeCat.Skeleton.{0} where
  obj m := FintypeCat.Skeleton.mk m.n
  map f := fun i => ULift.up (f i.down)

instance : toSkeleton.Faithful where
  map_injective {m n f g} h := by
    funext i
    exact congrArg ULift.down (congrFun h (ULift.up i))

instance : toSkeleton.Full where
  map_surjective f := ⟨fun i => (f (ULift.up i)).down, rfl⟩

end FinCat

/-! ## Affine reindexings -/

/-- An affine reindexing $i \mapsto a i + b$ from an axis of size `m` to an axis of size `n`,
the case of the diagram library's stride category on one axis. `stride` is $a$, `offset` is $b$, and `bound`
states that every index of the domain lands inside the codomain. -/
structure AffineReindexing (m n : ℕ) where
  stride : ℤ
  offset : ℤ
  bound : ∀ i : Fin m, 0 ≤ stride * i + offset ∧ stride * i + offset < n

namespace AffineReindexing

@[ext] lemma ext {m n : ℕ} {f g : AffineReindexing m n} (hs : f.stride = g.stride)
    (ho : f.offset = g.offset) : f = g := by
  cases f; cases g; simp_all

/-- The function `Fin m → Fin n` of an affine reindexing. -/
def toFun {m n : ℕ} (f : AffineReindexing m n) (i : Fin m) : Fin n :=
  ⟨(f.stride * i + f.offset).toNat, by
    have := f.bound i
    omega⟩

lemma toFun_val {m n : ℕ} (f : AffineReindexing m n) (i : Fin m) :
    ((f.toFun i : ℕ) : ℤ) = f.stride * i + f.offset := by
  have := f.bound i
  simp only [toFun]
  omega

/-- The identity reindexing $i \mapsto 1 \cdot i + 0$. -/
def id (m : ℕ) : AffineReindexing m m := ⟨1, 0, fun i => by simp⟩

/-- The composite of $i \mapsto a i + b$ and $j \mapsto a' j + b'$, which is
$i \mapsto (a' a) i + (a' b + b')$. -/
def comp {l m n : ℕ} (f : AffineReindexing l m) (g : AffineReindexing m n) :
    AffineReindexing l n :=
  ⟨g.stride * f.stride, g.stride * f.offset + g.offset, fun i => by
    have h := g.bound (f.toFun i)
    rw [toFun_val] at h
    constructor <;> linarith [h.1, h.2]⟩

@[simp] lemma toFun_id (m : ℕ) : (id m).toFun = _root_.id := by
  funext i
  apply Fin.ext
  have h := toFun_val (id m) i
  have : (((id m).toFun i : ℕ) : ℤ) = (i : ℕ) := by rw [h]; simp [id]
  exact_mod_cast this

@[simp] lemma toFun_comp {l m n : ℕ} (f : AffineReindexing l m) (g : AffineReindexing m n) :
    (f.comp g).toFun = g.toFun ∘ f.toFun := by
  funext i
  apply Fin.ext
  have h1 := toFun_val (f.comp g) i
  have h2 := toFun_val g (f.toFun i)
  have h3 := toFun_val f i
  simp only [Function.comp_apply]
  have : ((g.toFun (f.toFun i) : ℕ) : ℤ) = ((f.comp g).toFun i : ℕ) := by
    rw [h1, h2, h3]; simp only [comp]; ring
  exact_mod_cast this.symm

/-- On a domain with at least two indices, an affine reindexing is determined by its
function: the stride and offset are read from the images of `0` and `1`. -/
theorem toFun_injective {m n : ℕ} (hm : 2 ≤ m) :
    Function.Injective (toFun : AffineReindexing m n → Fin m → Fin n) := by
  intro f g h
  have h0 := congrArg (fun φ => ((φ ⟨0, by omega⟩ : Fin n) : ℤ)) h
  have h1 := congrArg (fun φ => ((φ ⟨1, by omega⟩ : Fin n) : ℤ)) h
  simp only [toFun_val] at h0 h1
  push_cast at h0 h1
  ext <;> linarith

/-- On a domain with one index the stride of an affine reindexing is invisible, so the
function of an affine reindexing does not determine its stride. -/
theorem toFun_not_injective_one : ¬ Function.Injective
    (toFun : AffineReindexing 1 1 → Fin 1 → Fin 1) := by
  intro h
  have := congrArg AffineReindexing.stride
    (h (a₁ := id 1) (a₂ := ⟨2, 0, fun i => by have := i.isLt; constructor <;> omega⟩)
      (funext fun _ => Subsingleton.elim _ _))
  simp [id] at this

end AffineReindexing

/-- The category of affine reindexings on one axis, whose objects are sizes. -/
@[ext]
structure AffineCat where
  n : ℕ
  deriving DecidableEq, Repr

instance : Category AffineCat where
  Hom m n := AffineReindexing m.n n.n
  id m := AffineReindexing.id m.n
  comp f g := AffineReindexing.comp f g
  id_comp f := by
    apply AffineReindexing.ext <;>
      simp [AffineReindexing.comp, AffineReindexing.id]
  comp_id f := by
    apply AffineReindexing.ext <;>
      simp [AffineReindexing.comp, AffineReindexing.id]
  assoc f g h := by
    apply AffineReindexing.ext <;>
      simp only [AffineReindexing.comp] <;> ring

/-- The affine reindexings are a special case of Fin: sending each affine reindexing to its
function is a functor, so identities and composites of affine reindexings go to identities
and composites of functions. The functor is faithful on the morphisms whose domain has at
least two indices, by `affineToFin_map_injective`. It is not faithful on a domain with one
index, where `AffineReindexing.toFun_not_injective_one` shows two strides with one
function. -/
def affineToFin : AffineCat ⥤ FinCat where
  obj m := ⟨m.n⟩
  map f := AffineReindexing.toFun f
  map_id m := AffineReindexing.toFun_id m.n
  map_comp f g := AffineReindexing.toFun_comp f g

/-- `affineToFin` is faithful on the morphisms whose domain has at least two indices. -/
theorem affineToFin_map_injective {m n : AffineCat} (hm : 2 ≤ m.n) :
    Function.Injective (fun f : m ⟶ n => affineToFin.map f) :=
  AffineReindexing.toFun_injective hm

/-! ## Reindexings between products of axes -/

/-- A product of axes, each with the size `size a`. It is an object of the category of
reindexings on several axes. -/
@[ext]
structure Shape (A : Type) (size : A → ℕ) where
  axes : List A
  deriving DecidableEq, Repr

namespace Shape

variable {A : Type} {size : A → ℕ}

/-- The elements of a product of axes: a tuple holding one index of each axis, WWM's
$\mathrm{El}(P) = \{\prod_i p_i\}$. -/
abbrev El (P : Shape A size) : Type := (i : Fin P.axes.length) → Fin (size P.axes[i])

/-- The category of reindexings between products of axes. A morphism $\eta : P \to Q$ is a
function on elements, as WWM's Definition "Indexing Category" requires. -/
instance : SmallCategory (Shape A size) where
  Hom P Q := P.El → Q.El
  id _ := id
  comp f g := g ∘ f

instance : AxesOfObject (Shape A size) A where
  axes P := P.axes

@[simp] lemma comp_apply {P Q R : Shape A size} (f : P ⟶ Q) (g : Q ⟶ R) (x : P.El) :
    (f ≫ g : P.El → R.El) x = g (f x) := rfl

/-- The count of elements of a product of axes, the product of the sizes. -/
lemma card_El (P : Shape A size) :
    Fintype.card P.El = (P.axes.map size).prod := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← List.prod_ofFn]
  exact congrArg _ (List.ofFn_getElem_eq_map _ _)

/-- The mixed-radix numbering of the elements of a product of axes, Mathlib's
`finPiFinEquiv`. The index of the first axis varies fastest: the tuple $(p_0, p_1, \dots)$
is numbered $p_0 + s_0 p_1 + s_0 s_1 p_2 + \cdots$, where $s_i$ is the size of the axis
at position $i$. -/
def flattenEquiv (P : Shape A size) :
    P.El ≃ Fin (∏ i : Fin P.axes.length, size P.axes[i]) :=
  finPiFinEquiv

/-- The category of products of axes read inside Fin. A product of axes goes to the count
of its elements, and a reindexing goes to the same function on elements, numbered by
`flattenEquiv`. -/
def flatten : Shape A size ⥤ FinCat where
  obj P := ⟨∏ i : Fin P.axes.length, size P.axes[i]⟩
  map {P Q} f := fun i => Q.flattenEquiv (f (P.flattenEquiv.symm i))
  map_id P := by funext i; exact P.flattenEquiv.apply_symm_apply i
  map_comp f g := by funext i; simp [Equiv.symm_apply_apply]

/-- `flatten` is faithful. The proof is immediate, because a morphism of `Shape A size` is
any function between element sets and `flatten` composes it with two bijections. -/
instance : (flatten (A := A) (size := size)).Faithful where
  map_injective {P Q f g} h := by
    funext x
    have := congrFun h (P.flattenEquiv x)
    simpa [flatten] using this

/-- `flatten` is full, for the same reason that it is faithful: every function between the
numbered element sets comes from a function between the element sets. -/
instance : (flatten (A := A) (size := size)).Full where
  map_surjective {P Q} φ :=
    ⟨fun x => Q.flattenEquiv.symm (φ (P.flattenEquiv x)), by
      funext i
      change Q.flattenEquiv (Q.flattenEquiv.symm
        (φ (P.flattenEquiv (P.flattenEquiv.symm i)))) = φ i
      exact (Q.flattenEquiv.apply_symm_apply _).trans
        (congrArg φ (P.flattenEquiv.apply_symm_apply i))⟩

/-- A one-axis shape is the object of Fin given by the size of its axis. -/
def single (a : A) : Shape A size := ⟨[a]⟩

private lemma index_eq_zero (a : A) (j : Fin (single (size := size) a).axes.length) :
    j = ⟨0, by simp [single]⟩ :=
  Fin.ext (by have := j.isLt; simp [single] at this; omega)

/-- The elements of a one-axis shape are the indices of its axis. -/
def singleElEquiv (a : A) : (single (size := size) a).El ≃ Fin (size a) where
  toFun x := x ⟨0, by simp [single]⟩
  invFun i := fun j => by
    have := index_eq_zero a j
    subst this
    exact i
  left_inv x := by
    funext j
    have := index_eq_zero a j
    subst this
    rfl
  right_inv i := rfl

/-- A reindexing of Fin between two axes, as a reindexing between one-axis shapes. -/
def ofFin {a b : A} (φ : Fin (size a) → Fin (size b)) :
    (single (size := size) a) ⟶ single b :=
  fun x => (singleElEquiv b).symm (φ (singleElEquiv a x))

end Shape

/-- A Fin reindexing between products of axes, packaged for the `reindexings` field of a
`Broadcasted`. Its `IndexingMorphism` instance is the one Mathlib's `Arrow` carries. -/
abbrev FinReindexing (A : Type) (size : A → ℕ) := Arrow (Shape A size)

namespace FinReindexing

variable {A : Type} {size : A → ℕ}

/-- The reindexing from `P` to `Q` given by a function on elements. -/
def mk {P Q : Shape A size} (f : P.El → Q.El) : FinReindexing A size :=
  Arrow.mk (X := P) (Y := Q) f

@[simp] lemma dom_mk {P Q : Shape A size} (f : P.El → Q.El) :
    IndexingMorphism.dom (mk f) = P.axes := rfl

@[simp] lemma cod_mk {P Q : Shape A size} (f : P.El → Q.El) :
    IndexingMorphism.cod (mk f) = Q.axes := rfl

end FinReindexing

end LeanNCD

namespace LeanNCD

open CategoryTheory

namespace Broadcasted

variable {O B A : Type} {size : A → ℕ}

/-- A broadcasted operation with one input and one output whose reindexing is the identity
of the degree `P`, the elementwise case of WWM's Definition "Weaves and Broadcasted
Operations" with a Fin reindexing. -/
def elementwise (o : O) (P : Shape A size) (inputWeave outputWeave : Weave B A) :
    Broadcasted O B A (FinReindexing A size) where
  operator := o
  inputWeaves := [inputWeave]
  outputWeaves := [outputWeave]
  reindexings := [FinReindexing.mk (𝟙 P)]

@[simp] lemma degree_elementwise (o : O) (P : Shape A size) (inputWeave outputWeave : Weave B A) :
    (elementwise o P inputWeave outputWeave).degree = P.axes := rfl

/-- An elementwise operation is well formed when each of its weaves has one `TILED` position
for each axis of the degree. -/
theorem wellFormed_elementwise (o : O) (P : Shape A size) (inputWeave outputWeave : Weave B A)
    (hin : inputWeave.tiledCount = P.axes.length)
    (hout : outputWeave.tiledCount = P.axes.length) :
    (elementwise o P inputWeave outputWeave).WellFormed where
  length_reindexings := rfl
  backupDegree_isSome_iff := by simp [elementwise]
  dom_reindexing := by
    rw [degree_elementwise]
    simp [elementwise]
  tiledCount_inputWeave := by simp [elementwise, hin]
  tiledCount_outputWeave := by
    rw [degree_elementwise]
    simp [elementwise, hout]

end Broadcasted

end LeanNCD
