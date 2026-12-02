/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import Mathlib.CategoryTheory.MarkovCategory.Basic
import para.algebra.GrabDropMonoidal
import para.algebra.GBDropGraph

/-!
# The grab-drop category is not Markov

The authors ruled on 2026-11-26 (`lean/the project notes, and
the project notes, Copying and Saving in the Taped Category.md`, section "Drops
and natural deletion") that "the Markov (natural deletion) property gets lost when we have
drops as they map to 1 but don't eliminate prior morphisms". This file proves it for the
grab-drop category $\mathrm{GB}(\mathcal{C})$ of the paper, Definition
"Grab/Drop Category", formalized as `GB C` in `para/data_structure/GrabDrop.lean`.

The drop $\sigma^\alpha(P) : P \to \mathbf{1}$ is a morphism to the unit whose drop tape
holds the slot `α`. A morphism of $\mathcal{C}$ is sent to a triplet with empty tapes. The
relation `GBTriplet.NamedRel` rearranges a tape by a `Tape.Reindexing`, which keeps the
names of the tape up to their order (`Tape.Reindexing.names_perm`). The names of the drop
tape are therefore an invariant of a morphism of `GB C`, and they separate the drop from
every morphism of $\mathcal{C}$.

* `GB.drop_ne_base`: the drop differs from the image of every morphism $P \to \mathbf{1}$ of
  $\mathcal{C}$, and `GB.drop_ne_baseDiscard` is the case of the deletion.
* `GB.not_subsingleton_hom_unit`: the unit of `GB C` is not terminal.
* `GB.not_discard_natural`: the deletion inherited from $\mathcal{C}$ is not natural, and
  the failing square is the one at the drop.
* `GB.isEmpty_markovCategory`: no Markov structure exists on `GB C` with its monoidal
  structure, whatever its copy and deletion, since a Markov category has a terminal unit.
  `GB.isEmpty_markovCategory_of_hom` and `GB.not_isTerminal_unit` prove it from any object
  `P` with a morphism to the unit, and `GB.isEmpty_markovCategory_of_object` from any object of
  a copy-discard category.
* `GB.base_comp_drop_ne_drop`: a drop does not absorb the morphism before it. Over `Type`, a
  base endomorphism other than the identity followed by a drop is not the drop, and
  `GB.base_comp_drop_injective` of `para/algebra/GBDropGraph.lean` shows that the composite
  determines the base morphism. `GB.base_comp_baseDiscard` is the contrast: in a Markov
  category a deletion absorbs what precedes it.

The quotient `MarkovTaped` of `para/algebra/TapedMarkov.lean` is Markov because it takes the
transfer, a drop with its grab, as one generator. Its docstring says how the two results
fit together.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace GB

section Braided

variable [BraidedCategory C]

/-- Two triplets that give one morphism of `GB C` have drop tapes with the same names, up
to their order. -/
theorem drop_names_perm_of_mk_eq {X Y : C} {t t' : GBTriplet X Y} (h : mk t = mk t') :
    t.drop.names.Perm t'.drop.names :=
  let ⟨_, τ, _⟩ := mk_eq_mk.1 h
  τ.names_perm

/-- The drop $\sigma^\alpha(P)$ is not the image of a morphism of $\mathcal{C}$: its drop
tape holds the name `α`, and the drop tape of a base morphism is empty. -/
theorem drop_ne_base (α : UID) (P : C) (f : P ⟶ 𝟙_ C) : drop α P ≠ base.map f := by
  intro h
  have := drop_names_perm_of_mk_eq h
  simp [Tape.names, Tape.slots, baseTriplet] at this

end Braided

section Symmetric

variable [SymmetricCategory C]

/-- The deletion inherited from $\mathcal{C}$ cannot be a natural deletion of `GB C` once
$\mathcal{C}$ has a morphism $P \to \mathbf{1}$: the drop and the base morphism are two
different morphisms $P \to \mathbf{1}$, so the unit of `GB C` is not terminal. -/
theorem not_subsingleton_hom_unit (P : C) (f : P ⟶ 𝟙_ C) :
    ¬ Subsingleton (of P ⟶ 𝟙_ (GB C)) := fun h =>
  drop_ne_base default P f (h.elim _ _)

/-- No Markov structure exists on `GB C` with its monoidal structure. In a Markov category
every morphism into the unit is the deletion (`MarkovCategory.eq_discard`), and in `GB C` the
drop $\sigma^\alpha(\mathbf{1})$ and the identity of the unit are two different morphisms
into the unit. -/
theorem isEmpty_markovCategory : IsEmpty (MarkovCategory (GB C)) := by
  refine ⟨fun M => ?_⟩
  have h₁ := MarkovCategory.eq_discard (C := GB C) (of (𝟙_ C)) (drop default (𝟙_ C))
  have h₂ := MarkovCategory.eq_discard (C := GB C) (of (𝟙_ C)) (base.map (𝟙 (𝟙_ C)))
  exact drop_ne_base default (𝟙_ C) (𝟙 _) (h₁.trans h₂.symm)

/-- No Markov structure exists on `GB C` once $\mathcal{C}$ has an object `P` with a morphism
`f` to the unit. The drop $\sigma^\alpha(P)$ and the image of `f` are two morphisms from `P` to
the unit, and a Markov category has one. The statement does not rest on the unit object:
`isEmpty_markovCategory` is its case $P = \mathbf{1}$. -/
theorem isEmpty_markovCategory_of_hom (P : C) (f : P ⟶ 𝟙_ C) : IsEmpty (MarkovCategory (GB C)) := by
  refine ⟨fun M => ?_⟩
  have h₁ := MarkovCategory.eq_discard (C := GB C) (of P) (drop default P)
  have h₂ := MarkovCategory.eq_discard (C := GB C) (of P) (base.map f)
  exact drop_ne_base default P f (h₁.trans h₂.symm)

/-- The unit of `GB C` is not terminal once $\mathcal{C}$ has an object `P` with a morphism to
the unit. -/
theorem not_isTerminal_unit (P : C) (f : P ⟶ 𝟙_ C) : IsEmpty (Limits.IsTerminal (𝟙_ (GB C))) :=
  ⟨fun ht => drop_ne_base default P f (ht.hom_ext _ _)⟩

end Symmetric

section CopyDiscard

variable [CopyDiscardCategory C]

/-- The drop $\sigma^\alpha(P) : P \to \mathbf{1}$ is not the deletion of `P` inherited
from $\mathcal{C}$. The drop keeps the value in the slot `α`, where a later grab reads it.
-/
theorem drop_ne_baseDiscard (α : UID) (P : C) : drop α P ≠ base.map ε[P] :=
  drop_ne_base α P ε[P]

/-- The deletion of `GB C` inherited from $\mathcal{C}$, $X \mapsto \langle 1,
\varepsilon_X, 1 \rangle$, is not natural. Its naturality square at the drop,
$\sigma^\alpha(P) \mathbin{;} \varepsilon_{\mathbf{1}} = \varepsilon_P$, fails, since
$\varepsilon_{\mathbf{1}}$ is the identity and the drop is not the deletion. A drop maps to
the unit without removing the morphisms before it. -/
theorem not_discard_natural :
    ¬ ∀ {X Y : GB C} (f : X ⟶ Y), f ≫ base.map ε[Y.as] = base.map ε[X.as] := by
  intro h
  apply drop_ne_baseDiscard (default : UID) (𝟙_ C)
  have := h (X := of (𝟙_ C)) (Y := of (𝟙_ C)) (drop default (𝟙_ C))
  refine Eq.trans ?_ this
  erw [CopyDiscardCategory.discard_unit, CategoryTheory.Functor.map_id, Category.comp_id]

/-- In a copy-discard category every object has the deletion, so no Markov structure exists on
`GB C` as soon as `C` has an object. -/
theorem isEmpty_markovCategory_of_object (P : C) : IsEmpty (MarkovCategory (GB C)) :=
  isEmpty_markovCategory_of_hom P ε[P]

end CopyDiscard

section Markov

variable [MarkovCategory C]

/-- A deletion absorbs the morphism before it: in a Markov category $\mathcal{C}$, a base
morphism `g` followed by the deletion inherited from $\mathcal{C}$ is the deletion of the domain
of `g`. `base_comp_drop_injective` and `base_comp_drop_ne_drop` show that a drop does not. -/
theorem base_comp_baseDiscard {P' P : C} (g : P' ⟶ P) :
    base.map g ≫ base.map ε[P] = base.map ε[P'] := by
  rw [← Functor.map_comp, MarkovCategory.eq_discard P' (g ≫ ε[P])]

end Markov

/-- A drop does not absorb the morphism before it. Over `Type`, a base endomorphism `g` other
than the identity, followed by the drop $\sigma^\alpha(P)$, is not the drop: the drop keeps the
value `g` computed, where a later grab reads it. Compare `base_comp_baseDiscard`, where the
deletion absorbs `g`. -/
theorem base_comp_drop_ne_drop {P : Type v} (α : UID) (g : P ⟶ P) (hg : g ≠ 𝟙 P) :
    base.map g ≫ drop α P ≠ drop α P := fun h =>
  hg (base_comp_drop_injective α
    (h.trans (by rw [CategoryTheory.Functor.map_id, Category.id_comp])))

end GB

end LeanNCD
