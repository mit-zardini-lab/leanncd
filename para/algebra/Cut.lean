/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.Glue
import para.algebra.GrabDropMonoidal

/-!
# The cut functors

The cut $\kappa_j$ of *Models are Morphisms* (the paper, Definition
"Taped Category", and the paper, item "Cut and glue") sends a
taped expression to the grab-drop expression of its chain `j`. It keeps the morphism `f j`
of a base morphism. It sends a transfer from the chain `s` to the chain `t` to a drop when
`j = s`, to a grab when `j = t`, and to the identity of the unit otherwise. the diagram library keeps the
cuts themselves: a `MultiCategory` of `para/data_structure/MultiCategory.py` is the list of
the cuts of an expression, one `Para` expression per row.

`FreeTapedCategory.cut j` is `FreeTapedCategory.lift` of the evaluation at `j` followed by
`GB.base`, so it is a strong monoidal functor by construction. The second half of the file
relates the cuts to the glue on two chains that pass values one way, from the chain `0` to
the chain `1`. `tieUnderlying` connects the drop tape of the cut at `0` to the grab tape of
the cut at `1`. `CutsTie e` states that the glue of `e` is the tie of representatives of
its two cuts along some reindexing of the drop tape of the first onto the grab tape of the
second. `cutsTie_base` and `cutsTie_transfer` prove it for the generators.
`CutsTieConjecture` states it for every expression. The conjecture is now a theorem:
`cutsTie` of `para/algebra/CutsTie.lean` proves it, and the name `CutsTieConjecture` is kept
as the statement that `cutsTie` proves.

A tape does not require its slots to have distinct names. When two slots share a name, the
cuts do not say which drop goes to which grab, and `CutsTie` asserts only that some
reindexing gives the glue. A reindexing keeps the name and the object of every slot, by
`Tape.Reindexing.slots_perm`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u

section GBLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A drop at an object equal to `Y` is the drop at `Y` after the identification. -/
theorem GB.drop_eq_eqToHom_comp (α : UID) {X Y : C} (h : X = Y) :
    GB.drop α X = eqToHom (congrArg GB.of h) ≫ GB.drop α Y := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- A grab at an object equal to `Y` is the grab at `Y` before the identification. -/
theorem GB.grab_eq_comp_eqToHom (α : UID) {X Y : C} (h : Y = X) :
    GB.grab α X = GB.grab α Y ≫ eqToHom (congrArg GB.of h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The drops of two slots are equal only when the slots have one name. A reindexing of the
drop tape keeps the names of its slots, so the drop of the slot `α` is not the drop of a
slot of another name. -/
theorem GB.drop_name_eq {α β : UID} {P : C} (h : GB.drop α P = GB.drop β P) : α = β := by
  obtain ⟨_, τ, _⟩ := GB.mk_eq_mk.1 h
  simpa [Tape.names, Tape.slots] using τ.names_perm

/-- The grabs of two slots are equal only when the slots have one name. -/
theorem GB.grab_name_eq {α β : UID} {P : C} (h : GB.grab α P = GB.grab β P) : α = β := by
  obtain ⟨σ, _, _⟩ := GB.mk_eq_mk.1 h
  simpa [Tape.names, Tape.slots] using σ.names_perm

end GBLemmas

namespace FreeTapedCategory

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, SymmetricCategory (C i)]
variable {link : ∀ s t : I, C s → C t → Prop}

/-- The half of the cut of a transfer that removes `P` from the chain `s`. On the chain `s`
it is the drop $\sigma(P)^\alpha$ of the slot `α`. On another chain the object is the unit,
and it is the identity of the unit. -/
def cutDropPart (j : I) (α : UID) (s : I) (P : C s) :
    GB.of (onChain s P j) ⟶ GB.of (𝟙_ (C j)) :=
  if h : j = s then GB.drop α (onChain s P j)
  else eqToHom (congrArg GB.of (onChain_of_ne P h))

/-- The half of the cut of a transfer that puts `Q` on the chain `t`. On the chain `t` it is
the grab $\lambda(Q)^\alpha$ of the slot `α`. On another chain it is the identity of the
unit. -/
def cutGrabPart (j : I) (α : UID) (t : I) (Q : C t) :
    GB.of (𝟙_ (C j)) ⟶ GB.of (onChain t Q j) :=
  if h : j = t then GB.grab α (onChain t Q j)
  else eqToHom (congrArg GB.of (onChain_of_ne Q h).symm)

/-- The cut of the transfer of the slot `α` from `P` on the chain `s` to `Q` on the chain
`t`, on the chain `j`: its drop part followed by its grab part. It is the drop of `P` when
`j = s ≠ t`, the grab of `Q` when `j = t ≠ s`, and the identity of the unit when `j` is
neither. The paper does not state the case `s = t = j`, which `tapedLink` excludes. The
cut then gives the drop of `P` followed by the grab of `Q` from the same slot, as
`graphs/processing/TransferReadings.lean:TapedStep.cut` does. -/
def cutTransfer (j : I) (α : UID) (s t : I) (P : C s) (Q : C t) :
    GB.of (onChain s P j) ⟶ GB.of (onChain t Q j) :=
  cutDropPart j α s P ≫ cutGrabPart j α t Q

/-- The cut $\kappa_j$ of the free taped category onto its chain `j`, into the grab-drop
category $\mathrm{GB}(\mathcal{C}_j)$, from the paper, Definition "Taped
Category", and the paper, item "Cut and glue". It sends the
object $\boxtimes_i X_i$ to $X_j$, the base morphism $\boxtimes_i f_i$ to $f_j$, and a
transfer to `cutTransfer`. the diagram library's counterpart is the row `j` of a `MultiCategory`, in
`para/data_structure/MultiCategory.py`. -/
def cut (j : I) : FreeTapedCategory C link ⥤ GB (C j) :=
  lift (Pi.eval C j ⋙ GB.base) (fun α s t P Q _ => cutTransfer j α s t P Q)

/-- The cut is a strong monoidal functor, as the paper,
item "Product", asks: the cut of a product is the product of the cuts. -/
instance (j : I) : (cut (link := link) j).Monoidal :=
  lift_monoidal _ _

variable (j : I)

@[simp]
theorem cut_obj (X : FreeTapedCategory C link) : (cut j).obj X = GB.of (X.chains j) := rfl

/-- The cut of a base morphism $\boxtimes_i f_i$ is the tape-free seed of $f_j$. -/
@[simp]
theorem cut_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (cut j).map (base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
      GB.base.map (f j) := rfl

@[simp]
theorem cut_map_baseHom {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (cut j).map (baseHom f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
      GB.base.map (f j) := rfl

theorem cut_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    (cut j).map (transfer α s t P Q h) = cutTransfer j α s t P Q := rfl

/-- The cut of a transfer on its source chain `s`, when the target chain is another one, is
the drop $\sigma(P)^\alpha$. -/
@[simp]
theorem cut_map_transfer_source (α : UID) {s t : I} (hst : s ≠ t) (P : C s) (Q : C t)
    (h : link s t P Q) :
    (cut s).map (transfer α s t P Q h) =
      eqToHom (congrArg GB.of (onChain_self s P)) ≫ GB.drop α P ≫
        eqToHom (congrArg GB.of (onChain_of_ne Q hst).symm) := by
  rw [cut_map_transfer, cutTransfer, cutDropPart, cutGrabPart,
    dite_eq_left_of_eq_true (eq_true rfl),
    dite_eq_right_of_eq_false (eq_false hst),
    GB.drop_eq_eqToHom_comp α (onChain_self s P), Category.assoc]

/-- The cut of a transfer on its target chain `t`, when the source chain is another one, is
the grab $\lambda(Q)^\alpha$. -/
@[simp]
theorem cut_map_transfer_target (α : UID) {s t : I} (hst : s ≠ t) (P : C s) (Q : C t)
    (h : link s t P Q) :
    (cut t).map (transfer α s t P Q h) =
      eqToHom (congrArg GB.of (onChain_of_ne P hst.symm)) ≫ GB.grab α Q ≫
        eqToHom (congrArg GB.of (onChain_self t Q).symm) := by
  rw [cut_map_transfer, cutTransfer, cutDropPart, cutGrabPart,
    dite_eq_right_of_eq_false (eq_false hst.symm),
    dite_eq_left_of_eq_true (eq_true rfl),
    GB.grab_eq_comp_eqToHom α (onChain_self t Q).symm]

/-- The cut of a transfer on a chain that is neither its source nor its target is the
identity of the unit. -/
@[simp]
theorem cut_map_transfer_other (α : UID) {s t : I} (P : C s) (Q : C t) (h : link s t P Q)
    (hs : j ≠ s) (ht : j ≠ t) :
    (cut j).map (transfer α s t P Q h) =
      eqToHom (congrArg GB.of ((onChain_of_ne P hs).trans (onChain_of_ne Q ht).symm)) := by
  rw [cut_map_transfer, cutTransfer, cutDropPart, cutGrabPart,
    dite_eq_right_of_eq_false (eq_false hs),
    dite_eq_right_of_eq_false (eq_false ht),
    eqToHom_trans]

/-- The cut of a transfer whose source and target are both the chain `j` is the drop of `P`
followed by the grab of `Q` from the same slot. -/
theorem cut_map_transfer_self (α : UID) (P : C j) (Q : C j) (h : link j j P Q) :
    (cut j).map (transfer α j j P Q h) =
      eqToHom (congrArg GB.of (onChain_self j P)) ≫ GB.drop α P ≫ GB.grab α Q ≫
        eqToHom (congrArg GB.of (onChain_self j Q).symm) := by
  rw [cut_map_transfer, cutTransfer, cutDropPart, cutGrabPart,
    dite_eq_left_of_eq_true (eq_true rfl),
    dite_eq_left_of_eq_true (eq_true rfl),
    GB.drop_eq_eqToHom_comp α (onChain_self j P),
    GB.grab_eq_comp_eqToHom α (onChain_self j Q).symm, Category.assoc]

/-- The cut of a product is the product of the cuts, up to the structure isomorphisms of
the evaluation at `j` and of `GB.base`. -/
theorem cut_map_tensorHom {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (cut j).map (f ⊗ₘ g) =
      Functor.OplaxMonoidal.δ (Pi.eval C j ⋙ GB.base) _ _ ≫
        ((cut j).map f ⊗ₘ (cut j).map g) ≫
          Functor.LaxMonoidal.μ (Pi.eval C j ⋙ GB.base) _ _ :=
  lift_map_tensorHom _ _ f g

omit [DecidableEq I] in
/-- The structure morphism $\delta$ of the evaluation at `j` followed by `GB.base` is the
identity. -/
@[simp]
theorem evalBase_δ (X Y : ∀ i, C i) :
    Functor.OplaxMonoidal.δ (Pi.eval C j ⋙ GB.base) X Y = 𝟙 _ := by
  rw [Functor.OplaxMonoidal.comp_δ]
  erw [Category.comp_id]
  exact GB.base.map_id _

omit [DecidableEq I] in
/-- The structure morphism $\mu$ of the evaluation at `j` followed by `GB.base` is the
identity. -/
@[simp]
theorem evalBase_μ (X Y : ∀ i, C i) :
    Functor.LaxMonoidal.μ (Pi.eval C j ⋙ GB.base) X Y = 𝟙 _ := by
  rw [Functor.LaxMonoidal.comp_μ]
  erw [Category.id_comp]
  exact GB.base.map_id _

/-- The cut of a product is the product of the cuts, the item "Product" of
the paper, $\kappa_j(F \otimes G) = \kappa_j(F) \otimes
\kappa_j(G)$. -/
@[simp]
theorem cut_map_tensorHom_eq {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') : (cut j).map (f ⊗ₘ g) = ((cut j).map f ⊗ₘ (cut j).map g) := by
  rw [cut_map_tensorHom, evalBase_δ, evalBase_μ]
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- The cut at the source chain records the name of the slot. Two transfers that differ
only in the name of their slot have different cuts, while
`glue_map_transfer_slot` shows that they have one glue. -/
theorem cut_map_transfer_source_eq_iff (α β : UID) {s t : I} (hst : s ≠ t) (P : C s)
    (Q : C t) (h : link s t P Q) :
    (cut s).map (transfer α s t P Q h) = (cut s).map (transfer β s t P Q h) ↔ α = β := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [cut_map_transfer_source (hst := hst), cut_map_transfer_source (hst := hst)] at e
  exact GB.drop_name_eq ((cancel_mono _).1 ((cancel_epi _).1 e))

/-- The cut at the target chain records the name of the slot. -/
theorem cut_map_transfer_target_eq_iff (α β : UID) {s t : I} (hst : s ≠ t) (P : C s)
    (Q : C t) (h : link s t P Q) :
    (cut t).map (transfer α s t P Q h) = (cut t).map (transfer β s t P Q h) ↔ α = β := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  rw [cut_map_transfer_target (hst := hst), cut_map_transfer_target (hst := hst)] at e
  exact GB.grab_name_eq ((cancel_mono _).1 ((cancel_epi _).1 e))

end FreeTapedCategory

section Specialisations

variable {I : Type w} [DecidableEq I]

/-- The cut $\kappa_j : \boxtimes_{i \in I} \mathcal{C} \to \mathrm{GB}(\mathcal{C})$ of the
taped category, the paper, Definition "Taped Category". -/
def Taped.cut {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (j : I) : Taped I C ⥤ GB C :=
  FreeTapedCategory.cut (C := fun _ => C) j

instance {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (j : I) :
    (Taped.cut (C := C) j).Monoidal :=
  inferInstanceAs (FreeTapedCategory.cut (C := fun _ => C) j).Monoidal

section TapedCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

@[simp]
theorem Taped.cut_map_base (j : I) {X Y : I → C} (f : X ⟶ Y) :
    (Taped.cut j).map (FreeTapedCategory.base.map f : (⟨X⟩ : Taped I C) ⟶ ⟨Y⟩) =
      GB.base.map (f j) := rfl

/-- The cut of a transfer of the taped category on its source chain is a drop. -/
@[simp]
theorem Taped.cut_map_transfer_source (α : UID) {s t : I} (hst : s ≠ t) (P : C) :
    (Taped.cut s).map (Taped.transfer α hst P) =
      eqToHom (congrArg GB.of (onChain_self (C := fun _ => C) s P)) ≫ GB.drop α P ≫
        eqToHom (congrArg GB.of (onChain_of_ne (C := fun _ => C) P hst).symm) :=
  FreeTapedCategory.cut_map_transfer_source (C := fun _ => C) α hst P P _

/-- The cut of a transfer of the taped category on its target chain is a grab. -/
@[simp]
theorem Taped.cut_map_transfer_target (α : UID) {s t : I} (hst : s ≠ t) (P : C) :
    (Taped.cut t).map (Taped.transfer α hst P) =
      eqToHom (congrArg GB.of (onChain_of_ne (C := fun _ => C) P hst.symm)) ≫ GB.grab α P ≫
        eqToHom (congrArg GB.of (onChain_self (C := fun _ => C) t P).symm) :=
  FreeTapedCategory.cut_map_transfer_target (C := fun _ => C) α hst P P _

/-- The cut of a transfer of the taped category on any other chain is the identity of the
unit. -/
@[simp]
theorem Taped.cut_map_transfer_other (α : UID) {s t j : I} (hst : s ≠ t) (P : C)
    (hs : j ≠ s) (ht : j ≠ t) :
    (Taped.cut j).map (Taped.transfer α hst P) =
      eqToHom (congrArg GB.of ((onChain_of_ne (C := fun _ => C) P hs).trans
        (onChain_of_ne (C := fun _ => C) P ht).symm)) :=
  FreeTapedCategory.cut_map_transfer_other (C := fun _ => C) j α P P _ hs ht

end TapedCut

section HeterogeneousCut

variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, SymmetricCategory (C i)] {D : Type*} [Category D]

/-- The cut $\kappa_j : \boxtimes_{i \in I} (\mathcal{C}_i, F_i) \to \mathrm{GB}(\mathcal{C}_j)$
of the heterogeneous taped category, the paper, item "Cut and
glue". It does not use the functors `F i`. -/
def HeterogeneousTaped.cut (F : ∀ i, C i ⥤ D) (j : I) : HeterogeneousTaped F ⥤ GB (C j) :=
  FreeTapedCategory.cut j

instance (F : ∀ i, C i ⥤ D) (j : I) : (HeterogeneousTaped.cut F j).Monoidal :=
  inferInstanceAs (FreeTapedCategory.cut (link := heterogeneousLink F) j).Monoidal

@[simp]
theorem HeterogeneousTaped.cut_map_base (F : ∀ i, C i ⥤ D) (j : I) {X Y : ∀ i, C i}
    (f : X ⟶ Y) :
    (HeterogeneousTaped.cut F j).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : HeterogeneousTaped F) ⟶ ⟨Y⟩) =
      GB.base.map (f j) := rfl

/-- The cut of a heterogeneous transfer on its source chain is the drop $\sigma(P_s)$. -/
@[simp]
theorem HeterogeneousTaped.cut_map_transfer_source (F : ∀ i, C i ⥤ D) (α : UID) {s t : I}
    (hst : s ≠ t) (P : C s) (Q : C t) (h : (F s).obj P = (F t).obj Q) :
    (HeterogeneousTaped.cut F s).map (HeterogeneousTaped.transfer F α P Q h) =
      eqToHom (congrArg GB.of (onChain_self s P)) ≫ GB.drop α P ≫
        eqToHom (congrArg GB.of (onChain_of_ne Q hst).symm) :=
  FreeTapedCategory.cut_map_transfer_source α hst P Q h

/-- The cut of a heterogeneous transfer on its target chain is the grab $\lambda(P_t)$. -/
@[simp]
theorem HeterogeneousTaped.cut_map_transfer_target (F : ∀ i, C i ⥤ D) (α : UID) {s t : I}
    (hst : s ≠ t) (P : C s) (Q : C t) (h : (F s).obj P = (F t).obj Q) :
    (HeterogeneousTaped.cut F t).map (HeterogeneousTaped.transfer F α P Q h) =
      eqToHom (congrArg GB.of (onChain_of_ne P hst.symm)) ≫ GB.grab α Q ≫
        eqToHom (congrArg GB.of (onChain_self t Q).symm) :=
  FreeTapedCategory.cut_map_transfer_target α hst P Q h

end HeterogeneousCut

end Specialisations

section Tie

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The morphism of `C` obtained from the cuts of a two-chain expression by tying the drop
tape of the first cut to the grab tape of the second. `f₀` is the underlying morphism of
the cut on the chain `0`, with the slot-free grab tape `A₀` and the drop tape `T₀`. `f₁` is
the underlying morphism of the cut on the chain `1`, with the grab tape `T₁` and the
slot-free drop tape `B₁`. The reindexing `r` matches each dropped slot to the grabbed slot
of the same name. The tie runs `f₀` on the chain `0`, hands its drop tape through `r` to
`f₁`, and runs `f₁` on the chain `1`. The tie is the tying of the shared slots in the worked
example of the paper, and the diagram library's `TieTapes` of
`para/algebra/tie_tapes.py`, on two chains that pass values one way. -/
def tieUnderlying {X₀ Y₀ X₁ Y₁ : C} {A₀ T₀ T₁ B₁ : Tape C}
    (f₀ : A₀.obj ⊗ X₀ ⟶ Y₀ ⊗ T₀.obj) (f₁ : T₁.obj ⊗ X₁ ⟶ Y₁ ⊗ B₁.obj)
    (a₀ : Tape.Reindexing .unit A₀) (r : Tape.Reindexing T₀ T₁)
    (b₁ : Tape.Reindexing B₁ .unit) : X₀ ⊗ X₁ ⟶ Y₀ ⊗ Y₁ :=
  ((λ_ X₀).inv ≫ a₀.iso.hom ▷ X₀ ≫ f₀ ≫ Y₀ ◁ r.iso.hom) ▷ X₁ ≫ (α_ _ _ _).hom ≫
    Y₀ ◁ (f₁ ≫ Y₁ ◁ b₁.iso.hom ≫ (ρ_ Y₁).hom)

variable (C) in
/-- The transfers of the homogeneous taped category on two chains in which values pass one
way, from the chain `0` to the chain `1`. -/
def oneWayLink : Fin 2 → Fin 2 → C → C → Prop :=
  fun s t P Q => s = 0 ∧ t = 1 ∧ P = Q

variable (C) in
/-- The taped category on the chains `0` and `1` of `C`, with transfers from `0` to `1`
only. -/
abbrev OneWayTaped := FreeTapedCategory (fun _ : Fin 2 => C) (oneWayLink C)

variable (C) in
/-- The glue of `OneWayTaped C`, with the chains in the order `0`, `1`. -/
def OneWayTaped.glue : OneWayTaped C ⥤ C :=
  LeanNCD.glue (C := fun _ => C) (fun _ => 𝟭 C) 0 [1] (by decide) (by decide)
    (fun _ _ _ _ h => eqToIso h.2.2)

/-- The transfer of `OneWayTaped C` of the slot `α`, carrying `P` from the chain `0` to
the chain `1`. -/
def OneWayTaped.transfer (α : UID) (P : C) :
    (⟨onChain (C := fun _ => C) 0 P⟩ : OneWayTaped C) ⟶ ⟨onChain (C := fun _ => C) 1 P⟩ :=
  FreeTapedCategory.transfer (C := fun _ => C) α (0 : Fin 2) 1 P P
    (show oneWayLink C 0 1 P P from ⟨rfl, rfl, rfl⟩)

/-- The glue of `e` is obtained from its two cuts by tying. There are representatives `t₀`
and `t₁` of the cuts of `e` on the chains `0` and `1`, a reindexing that empties the grab
tape of `t₀`, a reindexing that empties the drop tape of `t₁`, and a reindexing `r` of the
drop tape of `t₀` onto the grab tape of `t₁`, such that the glue of `e` is `tieUnderlying`
of the underlying morphisms.

The representatives are pinned to the actual cuts by the two equations. The only freedom is
the choice of `r`, which keeps the name and the object of every slot. A tape may hold two
slots of one name, so when names repeat, `r` is some matching of the slots by name, chosen
existentially, and need not be the one that follows the transfers of `e`. When the names of
the drop tape are distinct, as `Tape.NamesDistinct` states, the matching of slots by name is
unique. The formalization does not prove that two reindexings with one matching give one
isomorphism, which would need the coherence theorem for symmetric monoidal categories. -/
def CutsTie {X Y : Fin 2 → C} (e : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩) : Prop :=
  ∃ (t₀ : GBTriplet (X 0) (Y 0)) (t₁ : GBTriplet (X 1) (Y 1))
    (a₀ : Tape.Reindexing .unit t₀.grab) (r : Tape.Reindexing t₀.drop t₁.grab)
    (b₁ : Tape.Reindexing t₁.drop .unit),
    (FreeTapedCategory.cut 0).map e = GB.mk t₀ ∧ (FreeTapedCategory.cut 1).map e = GB.mk t₁ ∧
      (OneWayTaped.glue C).map e = tieUnderlying t₀.underlying t₁.underlying a₀ r b₁

/-- Tying the cuts of a base morphism $f_0 \boxtimes f_1$ gives its glue $f_0 \otimes f_1$.
Both cuts are tape-free, so the tie connects no slot. -/
theorem cutsTie_base {X Y : Fin 2 → C} (f : X ⟶ Y) :
    CutsTie (FreeTapedCategory.base.map f : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩) := by
  refine ⟨GB.baseTriplet (f 0), GB.baseTriplet (f 1), .refl _, .refl _, .refl _, rfl, rfl, ?_⟩
  change f 0 ⊗ₘ f 1 = _
  simp only [tieUnderlying, GB.baseTriplet, Tape.Reindexing.iso_refl, Iso.refl_hom,
    Tape.obj_unit]
  rw [tensorHom_def]
  monoidal

/-- Tying the cuts of a transfer gives its glue. The cut on the chain `0` is the drop
$\langle 1, \mathrm{id}_P, P_\alpha \rangle$, the cut on the chain `1` is the grab
$\langle P_\alpha, \mathrm{id}_P, 1 \rangle$, and connecting the dropped slot `α` to the
grabbed slot `α` gives the morphism $P \otimes 1 \to 1 \otimes P$ that the glue assigns to
the transfer. -/
theorem cutsTie_transfer (α : UID) (P : C) : CutsTie (OneWayTaped.transfer α P) := by
  refine ⟨⟨.unit, .slot α P, 𝟙 _⟩, ⟨.slot α P, .unit, 𝟙 _⟩, .refl _, .refl _, .refl _,
    ?_, ?_, ?_⟩
  · refine (FreeTapedCategory.cut_map_transfer_source
      (hst := (by decide : (0 : Fin 2) ≠ 1)) _ _ _ _).trans ?_
    calc _ = 𝟙 _ ≫ GB.drop α P ≫ 𝟙 _ := rfl
      _ = _ := by rw [Category.id_comp, Category.comp_id]; rfl
  · refine (FreeTapedCategory.cut_map_transfer_target
      (hst := (by decide : (0 : Fin 2) ≠ 1)) _ _ _ _).trans ?_
    calc _ = 𝟙 _ ≫ GB.grab α P ≫ 𝟙 _ := rfl
      _ = _ := by rw [Category.id_comp, Category.comp_id]; rfl
  · change ((𝟙 P ⊗ₘ (𝟙 (𝟙_ C) ≫ (Functor.Monoidal.εIso (𝟭 C)).inv)) ≫ (ρ_ P).hom) ≫ 𝟙 P ≫
        ((λ_ P).inv ≫ (((Functor.Monoidal.εIso (𝟭 C)).hom ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 P)) =
      tieUnderlying (X₀ := P) (Y₀ := 𝟙_ C) (X₁ := 𝟙_ C) (Y₁ := P) (A₀ := .unit)
        (T₀ := .slot α P) (T₁ := .slot α P) (B₁ := .unit) (𝟙 _) (𝟙 _) (.refl _) (.refl _)
        (.refl _)
    simp only [tieUnderlying, Tape.Reindexing.iso_refl, Iso.refl_hom, Tape.obj_unit,
      Tape.obj_slot, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
    simp

variable (C) in
/-- The claim of the paper that the glue of a taped expression is its
cuts tied along their shared slots, for two chains that pass values one way: every morphism
of `OneWayTaped C` satisfies `CutsTie`. The claim is a theorem. `cutsTie_base` and
`cutsTie_transfer` prove it for the generators, and `cutsTie` of
`para/algebra/CutsTie.lean` proves it for every morphism. As in `CutsTie`, the reindexing
that matches the two tapes is chosen existentially, so with repeated slot names the claim
says that some matching by name gives the glue. -/
def CutsTieConjecture : Prop :=
  ∀ {X Y : Fin 2 → C} (e : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩), CutsTie e

end Tie

end LeanNCD
