/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.data_structure.GrabDrop

/-!
# The drop graph of a grab-drop morphism of types

A morphism of the grab-drop category $\mathrm{GB}(\mathcal{C})$ of the paper,
Definition "Grab/Drop Category", is a triplet up to a reindexing of its tapes
(`GBTriplet.NamedRel`). `GB.dropSlots` of `para/algebra/TransferMove.lean` reads the named
objects of the drop tape, and forgets the underlying morphism. For $\mathcal{C} = \mathbf{Type}$
this file reads the underlying function as well. `Tape.values` lists the named values held by a
value of a tape, and a reindexing keeps them (`Tape.values_hom`). `GB.dropGraph` is the set of
triples $(x, y, m)$ for which a morphism can send the input `x` to the output `y` while dropping
the named values `m`. It is well defined on the quotient, it sends a composite to the relational
composite (`GB.dropGraph_comp`), and it separates morphisms that drop the same slots and differ
in their base part.

`GB.base_comp_drop_injective` is the formal content of the authors' remark of 2026-11-26 that a
drop maps to the unit "but doesn't eliminate prior morphisms": the composite of a base morphism
and a drop determines the base morphism.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe u

namespace Tape

/-- The named values held by a value of the object of a tape of types, one pair
$(\alpha, x)$ for each slot `α`. -/
def values : (B : Tape (Type u)) → B.obj → Multiset (UID × Σ T : Type u, T)
  | .unit, _ => 0
  | .slot α P, x => {(α, ⟨P, x⟩)}
  | .tensor l r, x => values l x.1 + values r x.2

/-- A reindexing keeps the named values of a tape: it moves the values with their slots. -/
theorem values_hom {A B : Tape (Type u)} (r : Reindexing A B) (a : A.obj) :
    values B (r.iso.hom a) = values A a := by
  induction r with
  | refl A => rfl
  | symm r ih =>
    have := ih (r.iso.inv a)
    rw [Iso.inv_hom_id_apply] at this
    exact this.symm
  | trans r s ihr ihs =>
    rw [← ihr a, ← ihs (r.iso.hom a)]
    rfl
  | tensor r s ihr ihs =>
    change values _ (r.iso.hom a.1) + values _ (s.iso.hom a.2) = _
    rw [ihr, ihs]
    rfl
  | associator A B D => exact (add_assoc _ _ _).symm
  | leftUnitor A => exact (zero_add _).symm
  | rightUnitor A => exact (add_zero _).symm
  | braiding A B => exact add_comm _ _

end Tape

namespace GBTriplet

variable {X Y Z : Type u}

/-- The underlying function of a composite of triplets of types, applied to a value. -/
theorem comp_underlying_apply (t : GBTriplet X Y) (s : GBTriplet Y Z) (sa : s.grab.obj)
    (ta : t.grab.obj) (x : X) :
    (t.comp s).underlying ((sa, ta), x) =
      ((s.underlying (sa, (t.underlying (ta, x)).1)).1,
        ((s.underlying (sa, (t.underlying (ta, x)).1)).2, (t.underlying (ta, x)).2)) := rfl

/-- The drop graph of a triplet of types: the triples $(x, y, m)$ for which some grabbed value
sends the input `x` to the output `y` while dropping the named values `m`. -/
def dropGraph (t : GBTriplet X Y) : Set (X × Y × Multiset (UID × Σ T : Type u, T)) :=
  {p | ∃ a b, t.underlying (a, p.1) = (p.2.1, b) ∧ t.drop.values b = p.2.2}

/-- A reindexing of the tapes keeps the drop graph. -/
theorem dropGraph_subset {t t' : GBTriplet X Y} (h : NamedRel t t') :
    dropGraph t ⊆ dropGraph t' := by
  obtain ⟨σ, τ, e⟩ := h
  rintro ⟨x, y, m⟩ ⟨a, b, hab, hm⟩
  refine ⟨σ.iso.hom a, (t'.underlying (σ.iso.hom a, x)).2, ?_, ?_⟩
  · have := congrArg (fun f => f (a, x)) e
    change t.underlying (a, x) = ((t'.underlying (σ.iso.hom a, x)).1,
      τ.iso.inv (t'.underlying (σ.iso.hom a, x)).2) at this
    rw [hab, Prod.mk.injEq] at this
    exact Prod.ext this.1.symm rfl
  · have := congrArg (fun f => f (a, x)) e
    change t.underlying (a, x) = ((t'.underlying (σ.iso.hom a, x)).1,
      τ.iso.inv (t'.underlying (σ.iso.hom a, x)).2) at this
    rw [hab, Prod.mk.injEq] at this
    rw [← hm, this.2]
    exact (Tape.values_hom τ.symm _).symm

/-- Two triplets related by `GBTriplet.NamedRel` have one drop graph. -/
theorem dropGraph_eq {t t' : GBTriplet X Y} (h : NamedRel t t') :
    dropGraph t = dropGraph t' :=
  Set.Subset.antisymm (dropGraph_subset h) (dropGraph_subset h.symm)

end GBTriplet

namespace GB

variable {X Y Z : Type u}

/-- The drop graph of a morphism of $\mathrm{GB}(\mathbf{Type})$: the triples $(x, y, m)$ for
which the morphism can send `x` to `y` while dropping the named values `m`. It is well defined
on the quotient by `GBTriplet.dropGraph_eq`. It sees the base part of a morphism, which
`GB.dropSlots` forgets. -/
def dropGraph (f : GB.of X ⟶ GB.of Y) : Set (X × Y × Multiset (UID × Σ T : Type u, T)) :=
  Quotient.liftOn f GBTriplet.dropGraph (fun _ _ h => GBTriplet.dropGraph_eq h)

/-- The drop graph of the class of a triplet is the drop graph of the triplet. -/
theorem dropGraph_mk (t : GBTriplet X Y) : dropGraph (mk t) = t.dropGraph := rfl

/-- The drop graph of a composite is the relational composite of the drop graphs, with the named
values added. -/
theorem dropGraph_comp (f : GB.of X ⟶ GB.of Y) (g : GB.of Y ⟶ GB.of Z) :
    dropGraph (f ≫ g) = {p | ∃ y m₁ m₂, (p.1, y, m₁) ∈ dropGraph f ∧
      (y, p.2.1, m₂) ∈ dropGraph g ∧ p.2.2 = m₂ + m₁} := by
  obtain ⟨t, rfl⟩ := exists_mk f
  obtain ⟨s, rfl⟩ := exists_mk g
  rw [mk_comp, dropGraph_mk, dropGraph_mk, dropGraph_mk]
  ext ⟨x, z, m⟩
  constructor
  · rintro ⟨⟨sa, ta⟩, ⟨sb, tb⟩, hab, hm⟩
    have hab' : (((s.underlying (sa, (t.underlying (ta, x)).1)).1,
        ((s.underlying (sa, (t.underlying (ta, x)).1)).2, (t.underlying (ta, x)).2)) :
          Z × s.drop.obj × t.drop.obj) = (z, (sb, tb)) := hab
    simp only [Prod.mk.injEq] at hab'
    refine ⟨(t.underlying (ta, x)).1, t.drop.values tb, s.drop.values sb, ⟨ta, tb, ?_, rfl⟩,
      ⟨sa, sb, ?_, rfl⟩, hm.symm⟩
    · exact Prod.ext rfl hab'.2.2
    · exact Prod.ext hab'.1 hab'.2.1
  · rintro ⟨y, m₁, m₂, ⟨ta, tb, h₁, rfl⟩, ⟨sa, sb, h₂, rfl⟩, rfl⟩
    refine ⟨(sa, ta), (sb, tb), ?_, rfl⟩
    have h₁' : t.underlying (ta, x) = ((y, tb) : Y × t.drop.obj) := h₁
    have h₂' : s.underlying (sa, y) = ((z, sb) : Z × s.drop.obj) := h₂
    change (((s.underlying (sa, (t.underlying (ta, x)).1)).1,
        ((s.underlying (sa, (t.underlying (ta, x)).1)).2, (t.underlying (ta, x)).2)) :
          Z × s.drop.obj × t.drop.obj) = (z, (sb, tb))
    rw [h₁']
    simp only
    rw [h₂']

/-- The drop graph of a base morphism is its graph, with nothing dropped. -/
theorem dropGraph_base (f : X ⟶ Y) :
    dropGraph (GB.base.map f) = {p | p.2.1 = f p.1 ∧ p.2.2 = 0} := by
  ext ⟨x, y, m⟩
  change _ ↔ y = f x ∧ m = 0
  constructor
  · rintro ⟨a, b, hab, hm⟩
    exact ⟨(congrArg Prod.fst hab).symm, hm.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩

/-- The drop graph of the drop $\sigma^\alpha(P)$: the input is dropped into the slot `α`. -/
theorem dropGraph_drop (α : UID) (P : Type u) :
    dropGraph (GB.drop α P) = {p | p.2.2 = {(α, ⟨P, p.1⟩)}} := by
  ext ⟨x, y, m⟩
  change _ ↔ m = {(α, ⟨P, x⟩)}
  constructor
  · rintro ⟨a, b, hab, hm⟩
    have hb : b = x := (congrArg Prod.snd hab).symm
    subst hb
    exact hm.symm
  · rintro rfl
    exact ⟨y, x, rfl, rfl⟩

/-- The drop graph of a cast is the graph of the identity, with nothing dropped. -/
theorem dropGraph_eqToHom (h : GB.of X = GB.of Y) :
    dropGraph (eqToHom h) = {p | HEq p.1 p.2.1 ∧ p.2.2 = 0} := by
  cases h
  ext ⟨x, y, m⟩
  change _ ↔ HEq x y ∧ m = 0
  constructor
  · rintro ⟨a, b, hab, hm⟩
    exact ⟨heq_of_eq (congrArg Prod.fst hab), hm.symm⟩
  · rintro ⟨h, rfl⟩
    cases eq_of_heq h
    exact ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩


/-- The drop graph of a base morphism `g` followed by the drop: the drop keeps `g` of the input.
-/
theorem dropGraph_base_comp_drop {P' P : Type u} (g : P' ⟶ P) (α : UID) :
    dropGraph (GB.base.map g ≫ GB.drop α P) = {p | p.2.2 = {(α, ⟨P, g p.1⟩)}} := by
  rw [dropGraph_comp, dropGraph_base, dropGraph_drop]
  ext ⟨x, y, m⟩
  change (∃ z m₁ m₂, (z = g x ∧ m₁ = 0) ∧ m₂ = {(α, ⟨P, z⟩)} ∧ m = m₂ + m₁) ↔
    m = {(α, ⟨P, g x⟩)}
  constructor
  · rintro ⟨z, m₁, m₂, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact add_zero _
  · rintro rfl
    exact ⟨g x, 0, _, ⟨rfl, rfl⟩, rfl, (add_zero _).symm⟩

/-- A drop does not absorb the morphism before it: the composite of a base morphism `g` and the
drop $\sigma^\alpha(P)$ determines `g`. -/
theorem base_comp_drop_injective {P' P : Type u} (α : UID) {g g' : P' ⟶ P}
    (h : GB.base.map g ≫ GB.drop α P = GB.base.map g' ≫ GB.drop α P) : g = g' := by
  have hg := congrArg dropGraph h
  rw [dropGraph_base_comp_drop, dropGraph_base_comp_drop] at hg
  ext x
  have hx : ((x, PUnit.unit, {(α, ⟨P, g x⟩)}) : P' × 𝟙_ (Type u) × _) ∈
      {p : P' × 𝟙_ (Type u) × Multiset (UID × Σ T : Type u, T) | p.2.2 = {(α, ⟨P, g' p.1⟩)}} :=
    hg ▸ rfl
  have hx' : ({(α, ⟨P, g x⟩)} : Multiset (UID × Σ T : Type u, T)) = {(α, ⟨P, g' x⟩)} := hx
  rw [Multiset.singleton_inj, Prod.mk.injEq] at hx'
  exact eq_of_heq (Sigma.mk.inj hx'.2).2

end GB

end LeanNCD
