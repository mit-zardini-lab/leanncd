/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Lifting a morphism over an axis

*Models are Morphisms* reads the lift $[f; a]$ of a morphism $f$ over an axis $a$ as the
monoidal product of one copy of $f$ for each index of the axis,
$[f; a] \equiv \prod_{i \in a} f$ (the paper, Figure "lifting").
*Weaves, Wires, and Morphisms* writes the lift of a category as $[\mathcal{C}; \mathcal{I}]$
(`deep_sections/2Category.tex`). the diagram library's counterpart is `algebra/factor_out_lift.py`, which
rewrites a broadcast as a lift.

`liftFunctor C n` is the `n`-fold monoidal power, the lift over an axis of size `n`. Its
object at $X$ is $(\cdots((I \otimes X) \otimes X) \cdots) \otimes X$ with `n` copies of $X$,
and its morphism at $f$ is $f$ tensored with itself `n` times in the same bracketing. Position
`i` of the lift is the `i`-th copy from the left, so the last position is the outermost right
factor. `algebra/LiftFin.lean` and `algebra/SymmetricActionLift.lean` rely on this bracketing.
In a braided category the functor is monoidal, which is the statement that a broadcast
distributes over the monoidal product: $[f \otimes g; a] \cong [f; a] \otimes [g; a]$.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The functor that sends every object to the monoidal unit, the lift over an axis of size
zero. -/
def constUnitFunctor : C ⥤ C := (Functor.const C).obj (𝟙_ C)

/-- The lift over an axis of size `n`, the functor $X \mapsto [X; n] = \prod_{i < n} X$ of
the paper's $[f; a] \equiv \prod_{i \in a} f$ (the paper, Figure
"lifting"). the diagram library's counterpart is the lift that `algebra/factor_out_lift.py` factors out of
a broadcast. The product is nested to the left: $[X; 0] = I$ and
$[X; n + 1] = [X; n] \otimes X$. Position `i < n` of $[X; n + 1]$ is position `i` of the left
factor $[X; n]$, and position `n` is the right factor $X$. `algebra/LiftFin.lean` reads the
positions in this order, and `liftReverse` of `algebra/SymmetricActionLift.lean` depends on
the bracketing. -/
def liftFunctor : Nat → C ⥤ C
  | 0 => constUnitFunctor C
  | n + 1 => Functor.prod' (liftFunctor n) (𝟭 C) ⋙ tensor C

variable {C}

/-- The lift over an axis of size zero sends every object to the unit. -/
@[simp] lemma liftFunctor_zero_obj (X : C) : (liftFunctor C 0).obj X = 𝟙_ C := rfl

/-- The lift over an axis of size zero sends every morphism to the identity of the unit. -/
@[simp] lemma liftFunctor_zero_map {X Y : C} (f : X ⟶ Y) : (liftFunctor C 0).map f = 𝟙 _ := rfl

/-- The lift over an axis of size `n + 1` is the lift over `n` tensored on the right with `X`. -/
@[simp] lemma liftFunctor_succ_obj (n : Nat) (X : C) :
    (liftFunctor C (n + 1)).obj X = (liftFunctor C n).obj X ⊗ X := rfl

/-- The lift of a morphism over an axis of size `n + 1` is its lift over `n` tensored on the
right with the morphism. -/
@[simp] lemma liftFunctor_succ_map (n : Nat) {X Y : C} (f : X ⟶ Y) :
    (liftFunctor C (n + 1)).map f = (liftFunctor C n).map f ⊗ₘ f := rfl

/-- The lift over a product of axes with the sizes `sizes`, as the lift over the first axis of
the lift over the rest. A degree of a `Broadcasted` whose axes have the sizes `sizes` lifts
its target operation through this functor. -/
def liftOverAxes : List Nat → C ⥤ C
  | [] => 𝟭 C
  | n :: sizes => liftOverAxes sizes ⋙ liftFunctor C n

/-- The lift of a morphism over an axis of size `n`, the paper's $[f; a] \equiv
\prod_{i \in a} f$ (the paper, Figure "lifting"), nested to the left
as `liftFunctor` is. -/
abbrev lift (n : Nat) {X Y : C} (f : X ⟶ Y) :
    (liftFunctor C n).obj X ⟶ (liftFunctor C n).obj Y :=
  (liftFunctor C n).map f

/-- Lifting preserves identities. -/
lemma lift_id (n : Nat) (X : C) : lift n (𝟙 X) = 𝟙 _ :=
  (liftFunctor C n).map_id X

/-- Lifting preserves composition: $[f ; g; a] = [f; a] ; [g; a]$. -/
lemma lift_comp (n : Nat) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lift n (f ≫ g) = lift n f ≫ lift n g :=
  (liftFunctor C n).map_comp f g

/-- The lift over an axis of size one is the morphism itself, up to the left unitor. -/
def liftOneIso : liftFunctor C 1 ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => λ_ X) (fun f => by simp [tensorHom_def])

/-- The functor to the unit is monoidal, with every structure map a unitor of the unit. -/
instance constUnitFunctorMonoidal : (constUnitFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ C)
      μIso_hom_natural_left := fun _ _ => by simp [constUnitFunctor]
      μIso_hom_natural_right := fun _ _ => by simp [constUnitFunctor]
      associativity := fun _ _ _ => by
        simp only [constUnitFunctor, Functor.const_obj_obj, Functor.const_obj_map,
          Category.comp_id]
        monoidal_coherence
      left_unitality := fun _ => by
        simp only [constUnitFunctor, Functor.const_obj_obj, Functor.const_obj_map,
          Iso.refl_hom, Category.comp_id, id_whiskerRight, Category.id_comp]
      right_unitality := fun _ => by
        simp only [constUnitFunctor, Functor.const_obj_obj, Functor.const_obj_map,
          Iso.refl_hom, Category.comp_id, whiskerLeft_id, Category.id_comp]
        exact unitors_equal.symm }

variable [BraidedCategory C]

/-- In a braided category the lift over an axis of size `n` is a monoidal functor. Its
structure map $[X; a] \otimes [Y; a] \to [X \otimes Y; a]$ interleaves the copies by the
braiding, which is the statement that a broadcast distributes over the monoidal product. -/
instance liftFunctorMonoidal : (n : Nat) → (liftFunctor C n).Monoidal
  | 0 => constUnitFunctorMonoidal
  | n + 1 =>
    letI := liftFunctorMonoidal n
    inferInstanceAs (Functor.prod' (liftFunctor C n) (𝟭 C) ⋙ tensor C).Monoidal

/-- The isomorphism $[X; a] \otimes [Y; a] \cong [X \otimes Y; a]$ of a braided category. -/
def liftTensorIso (n : Nat) (X Y : C) :
    (liftFunctor C n).obj X ⊗ (liftFunctor C n).obj Y ≅ (liftFunctor C n).obj (X ⊗ Y) :=
  Functor.Monoidal.μIso (liftFunctor C n) X Y

/-- A broadcast distributes over the monoidal product: lifting $f \otimes g$ is lifting each
and interleaving the copies by `liftTensorIso`. -/
lemma lift_tensor (n : Nat) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    lift n (f ⊗ₘ g) =
      (liftTensorIso n X Y).inv ≫ (lift n f ⊗ₘ lift n g) ≫ (liftTensorIso n X' Y').hom := by
  rw [lift, Functor.Monoidal.map_tensor]
  rfl

/-- The lift of the unit is the unit, up to isomorphism. -/
def liftUnitIso (n : Nat) : 𝟙_ C ≅ (liftFunctor C n).obj (𝟙_ C) :=
  Functor.Monoidal.εIso (liftFunctor C n)

/-- The lift over a product of axes is monoidal in a braided category. -/
instance liftOverAxesMonoidal : (sizes : List Nat) → (liftOverAxes (C := C) sizes).Monoidal
  | [] => inferInstanceAs (𝟭 C).Monoidal
  | n :: sizes =>
    letI := liftOverAxesMonoidal sizes
    inferInstanceAs (liftOverAxes sizes ⋙ liftFunctor C n).Monoidal

end LeanNCD
