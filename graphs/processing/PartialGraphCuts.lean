/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import graphs.processing.TransferReadings
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded

/-!
# When a family of partial graphs is the family of cuts of a taped term

`graphs/processing/TransferReadings.lean` reads a transfer within an expression in two ways:
as a taped term, and as a family of partial graphs, one grab-drop expression per chain,
which the glue joins by the UIDs of their slots and nodes. `PartialGraphsAreCutsConjecture`
asks when the family is the family of cuts of a well-scoped taped term, up to reordering the
steps of each cut. This file proves it as `partialGraphsAreCuts`.

The proof goes through an interleaving. An interleaving of a family is a single list of its
steps, each tagged with its chain, that holds the steps of every chain. It is scoped when
each step reads only the domain or nodes written by an earlier step.
`cuts_of_scopedInterleaving` proves that a family with a scoped interleaving, one producer
for each node, and a drop for each slot it grabs, is the family of cuts of a well-scoped
taped term, up to reordering the steps of each cut. The term is `assemble L`: it keeps the
base steps and the drops in the order of the interleaving, and places at each drop every
grab of its slot. `scopedInterleaving_of_wellScoped` proves the converse.
`partialGraphsAreCuts_of_scoped_glue` takes the chains in their listed order as the
interleaving, which covers two chains that pass values one way, the case that `cutsTie` of
`para/algebra/CutsTie.lean` proves for the morphisms. `acyclicGlueHasScopedInterleaving`
finds a scoped interleaving of every family with an acyclic glue by a topological sort, and
`partialGraphsAreCuts_of_topologicalSort` concludes.

Every one of these results discards the order of the steps within each cut, so a partial
graph is read as the bag of steps of its chain. `PartialGraphsAreCutsInOrder` states, as a
conjecture, the version in which each cut is recovered in its listed order.
-/

namespace LeanNCD

namespace PartialCuts

open scoped List

variable {M Chain : Type*}

/-- A step of a family of partial graphs, tagged with its chain. -/
abbrev Occ (M Chain : Type*) := Chain × GBStep M

/-- The hyperedges of a list of tagged steps. -/
def edges (L : List (Occ M Chain)) : List (HyperEdge (TapeLabel M)) := L.map (fun o => o.2.glue)

/-- The nodes the steps of a list write. -/
def cods (L : List (Occ M Chain)) : List UID := (edges L).flatMap HyperEdge.cod

/-- The slots that the drops of a list write. -/
def dropSlots (L : List (Occ M Chain)) : List UID :=
  L.filterMap fun o => match o.2 with
    | .drop σ _ => some σ
    | _ => none

/-- The grabs of the slot `σ` in a list, each as its chain and the node it writes. -/
def slotGrabs (σ : UID) (L : List (Occ M Chain)) : List (Chain × UID) :=
  L.filterMap fun o => match o.2 with
    | .grab σ' w => if σ' = σ then some (o.1, w) else none
    | _ => none

/-- The step of the taped term that a tagged step becomes: a base morphism stays, a drop
becomes the transfer of its slot with every grab of the slot in `L`, and a grab becomes
nothing, since its transfer stands at the drop. -/
def toStep (L : List (Occ M Chain)) : Occ M Chain → Option (TapedStep M Chain)
  | (j, .base e) => some (.base j e)
  | (j, .drop σ v) => some (.transfer σ j v (slotGrabs σ L))
  | (_, .grab _ _) => none

/-- The taped term assembled from an interleaving. -/
def assemble (L : List (Occ M Chain)) : TapedExpr M Chain := L.filterMap (toStep L)

/-- The cut of a step on the chains that satisfy `p`. -/
def stepCut (p : Chain → Bool) : TapedStep M Chain → List (GBStep M)
  | .base c e => if p c then [.base e] else []
  | .transfer σ s v gs =>
    (if p s then [.drop σ v] else []) ++ (gs.filter (fun g => p g.1)).map (fun g => .grab σ g.2)

private theorem cut_eq_stepCut [DecidableEq Chain] (j : Chain) (st : TapedStep M Chain) :
    st.cut j = stepCut (fun c => decide (c = j)) st := by
  cases st <;> simp [TapedStep.cut, stepCut]

private theorem glue_eq_stepCut (st : TapedStep M Chain) :
    st.glue = (stepCut (fun _ => true) st).map GBStep.glue := by
  cases st <;> simp [TapedStep.glue, stepCut, GBStep.glue]

/-- The steps of a list that are not grabs, on the chains satisfying `p`. -/
def nonGrab (p : Chain → Bool) : Occ M Chain → List (GBStep M)
  | (j, .base e) => if p j then [.base e] else []
  | (j, .drop σ v) => if p j then [.drop σ v] else []
  | (_, .grab _ _) => []

/-- The grabs of a list, on the chains satisfying `p`. -/
def grabPart (p : Chain → Bool) : Occ M Chain → List (GBStep M)
  | (j, .grab σ w) => if p j then [.grab σ w] else []
  | _ => []

/-- The grabs that the transfer of a drop places, on the chains satisfying `p`. -/
def dropGrabs (p : Chain → Bool) (L : List (Occ M Chain)) : Occ M Chain → List (GBStep M)
  | (_, .drop σ _) => ((slotGrabs σ L).filter (fun g => p g.1)).map (fun g => .grab σ g.2)
  | _ => []

/-- The slot a grab reads. -/
def grabSlot : GBStep M → Option UID
  | .grab σ _ => some σ
  | _ => none

private theorem perm_flatMap_append {α β : Type*} (L : List α) (f g : α → List β) :
    L.flatMap (fun a => f a ++ g a) ~ L.flatMap f ++ L.flatMap g := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- Grouping a list by keys drawn from a list without repetition, which covers every key of
the list, permutes the list. -/
theorem perm_flatMap_filter {α κ : Type*} [DecidableEq κ] (key : α → Option κ) :
    ∀ (ks : List κ) (xs : List α), ks.Nodup → (∀ x ∈ xs, ∃ k ∈ ks, key x = some k) →
      ks.flatMap (fun k => xs.filter (fun x => key x = some k)) ~ xs
  | [], xs, _, hcov => by
    cases xs with
    | nil => simp
    | cons x xs => obtain ⟨k, hk, -⟩ := hcov x (by simp); simp at hk
  | k :: ks, xs, hnd, hcov => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    have hrest : ks.flatMap (fun k' => xs.filter (fun x => key x = some k')) =
        ks.flatMap (fun k' => (xs.filter (fun x => !decide (key x = some k))).filter
          (fun x => key x = some k')) := by
      refine List.flatMap_congr fun k' hk' => ?_
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases h : key x = some k'
      · have : k' ≠ k := fun h' => hnd.1 (h' ▸ hk')
        simp [h, this]
      · simp [h]
    rw [hrest]
    refine (List.Perm.append_left _ (perm_flatMap_filter key ks _ hnd.2 ?_)).trans
      (List.filter_append_perm _ xs)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨k', hk', hkey⟩ := hcov x hx.1
    rcases List.mem_cons.1 hk' with rfl | hk'
    · simp [hkey] at hx
    · exact ⟨k', hk', hkey⟩

section Perm

variable (p : Chain → Bool)

private theorem flatMap_stepCut_assemble (L : List (Occ M Chain)) :
    ∀ L₀ : List (Occ M Chain), (L₀.filterMap (toStep L)).flatMap (stepCut p) =
      L₀.flatMap (fun o => nonGrab p o ++ dropGrabs p L o)
  | [] => rfl
  | (j, .base e) :: L₀ => by
    simp [toStep, stepCut, nonGrab, dropGrabs, flatMap_stepCut_assemble L L₀]
  | (j, .drop σ v) :: L₀ => by
    simp [toStep, stepCut, nonGrab, dropGrabs, flatMap_stepCut_assemble L L₀]
  | (j, .grab σ w) :: L₀ => by
    simp [List.filterMap_cons, toStep, nonGrab, dropGrabs, flatMap_stepCut_assemble L L₀]

private theorem filter_map_eq (L : List (Occ M Chain)) :
    (L.filter (fun o => p o.1)).map Prod.snd =
      L.flatMap (fun o => nonGrab p o ++ grabPart p o) := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    obtain ⟨j, st⟩ := o
    cases st <;> by_cases hj : p j <;> simp [nonGrab, grabPart, hj, ih]

private theorem slotGrabs_filter_eq (σ : UID) (L : List (Occ M Chain)) :
    ((slotGrabs σ L).filter (fun g => p g.1)).map (fun g => GBStep.grab σ g.2) =
      (L.flatMap (grabPart p)).filter (fun x => grabSlot x = some σ) := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    obtain ⟨j, st⟩ := o
    cases st with
    | base e => simpa [slotGrabs, grabPart] using ih
    | drop τ v => simpa [slotGrabs, grabPart] using ih
    | grab τ w =>
      by_cases hτ : τ = σ <;> by_cases hj : p j <;>
        simp_all [slotGrabs, grabPart, grabSlot]

private theorem flatMap_dropGrabs_eq (L : List (Occ M Chain)) :
    ∀ L₀ : List (Occ M Chain), L₀.flatMap (dropGrabs p L) =
      (dropSlots L₀).flatMap (fun σ => (L.flatMap (grabPart p)).filter
        (fun x => grabSlot x = some σ))
  | [] => rfl
  | (j, .base e) :: L₀ => by simp [dropGrabs, dropSlots, flatMap_dropGrabs_eq L L₀]
  | (j, .grab σ w) :: L₀ => by simp [dropGrabs, dropSlots, flatMap_dropGrabs_eq L L₀]
  | (j, .drop σ v) :: L₀ => by
    have := flatMap_dropGrabs_eq L L₀
    simp only [dropSlots] at this
    simp [dropGrabs, dropSlots, this, slotGrabs_filter_eq]

/-- Each grab of the list reads a slot that a drop of the list writes. -/
def GrabsHaveDrops (L : List (Occ M Chain)) : Prop :=
  ∀ i σ w, ((i, .grab σ w) : Occ M Chain) ∈ L → σ ∈ dropSlots L

private theorem perm_cut_assemble (L : List (Occ M Chain)) (hnd : (dropSlots L).Nodup)
    (hg : GrabsHaveDrops L) :
    (assemble L).flatMap (stepCut p) ~ (L.filter (fun o => p o.1)).map Prod.snd := by
  rw [assemble, flatMap_stepCut_assemble, filter_map_eq]
  refine (perm_flatMap_append _ _ _).trans
    ((List.Perm.append_left _ ?_).trans (perm_flatMap_append _ _ _).symm)
  rw [flatMap_dropGrabs_eq]
  refine perm_flatMap_filter grabSlot _ _ hnd fun x hx => ?_
  obtain ⟨o, ho, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨j, st⟩ := o
  cases st with
  | base e => simp [grabPart] at hx
  | drop τ v => simp [grabPart] at hx
  | grab τ w =>
    by_cases hj : p j
    · simp only [grabPart, hj, ite_true, List.mem_singleton] at hx
      subst hx
      exact ⟨τ, hg j τ w ho, rfl⟩
    · simp [grabPart, hj] at hx

end Perm

/-- The slots the drops of a list write are among the nodes the list writes, in order. -/
theorem dropSlots_sublist_cods (L : List (Occ M Chain)) : (dropSlots L).Sublist (cods L) := by
  induction L with
  | nil => simp [dropSlots, cods]
  | cons o L ih =>
    obtain ⟨j, st⟩ := o
    simp only [dropSlots, cods, edges] at ih ⊢
    cases st with
    | base e =>
      simp only [List.filterMap_cons, List.map_cons, List.flatMap_cons]
      exact ih.trans (List.sublist_append_right _ _)
    | drop σ v =>
      simp only [List.filterMap_cons, List.map_cons, List.flatMap_cons]
      exact ih.cons_cons σ
    | grab σ w =>
      simp only [List.filterMap_cons, List.map_cons, List.flatMap_cons]
      exact ih.trans (List.sublist_append_right _ _)

/-- The glue of the term assembled from a list holds the hyperedges of the list, up to
order. -/
theorem glue_edges_perm (L : List (Occ M Chain)) (hnd : (dropSlots L).Nodup)
    (hg : GrabsHaveDrops L) : (assemble L).glue.edges ~ edges L := by
  have h := (perm_cut_assemble (fun _ => true) L hnd hg).map GBStep.glue
  simp only [List.filter_true, List.map_map] at h
  change _ ~ List.map (GBStep.glue ∘ Prod.snd) L
  have e : (assemble L).glue.edges = ((assemble L).flatMap (stepCut fun _ => true)).map
      GBStep.glue := by
    simp only [TapedExpr.glue, List.map_flatMap]
    exact List.flatMap_congr fun st _ => glue_eq_stepCut st
  rw [e]
  exact h

section Scoped

/-- Scoping is monotone in the available nodes. -/
theorem scoped_mono {L : Type*} : ∀ {a b : List UID} (es : List (HyperEdge L)),
    (∀ v ∈ a, v ∈ b) → Scoped a es → Scoped b es
  | _, _, [], _, _ => trivial
  | _, _, e :: es, hab, ⟨hd, hs⟩ =>
    ⟨fun v hv => hab v (hd v hv), scoped_mono es (fun v hv => by
      rcases List.mem_append.1 hv with hv | hv
      · exact List.mem_append_left _ (hab v hv)
      · exact List.mem_append_right _ hv) hs⟩

private theorem cod_transfer (σ : UID) (s : Chain) (v : UID) (gs : List (Chain × UID)) :
    ((TapedStep.transfer (M := M) σ s v gs).glue).flatMap HyperEdge.cod = σ :: gs.map Prod.snd := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [TapedStep.glue, List.flatMap_cons, List.map_cons, TapeLabel.dropEdge,
      TapeLabel.grabEdge] at ih ⊢
    simpa using ih

/-- The nodes the assembled steps of `L₁` write. -/
def ecods (L L₁ : List (Occ M Chain)) : List UID :=
  ((L₁.filterMap (toStep L)).flatMap TapedStep.glue).flatMap HyperEdge.cod

private theorem mem_ecods {L L₁ : List (Occ M Chain)} {o : Occ M Chain} (ho : o ∈ L₁)
    {st : TapedStep M Chain} (hst : toStep L o = some st) {v : UID}
    (hv : v ∈ st.glue.flatMap HyperEdge.cod) : v ∈ ecods L L₁ := by
  simp only [ecods, List.mem_flatMap, List.mem_filterMap] at hv ⊢
  obtain ⟨e, he, hve⟩ := hv
  exact ⟨e, ⟨st, ⟨o, ho, hst⟩, he⟩, hve⟩

private theorem lift_mem {dom a b : List UID} (hsub : ∀ v ∈ a, v ∈ dom ++ b) :
    ∀ v ∈ dom ++ a, v ∈ dom ++ b := fun v hv => by
  rcases List.mem_append.1 hv with h | h
  · exact List.mem_append_left _ h
  · exact hsub v h

private theorem scoped_assemble_aux (L : List (Occ M Chain)) (dom : List UID)
    (hn : (dom ++ cods L).Nodup) (hg : GrabsHaveDrops L) :
    ∀ (L₂ L₁ : List (Occ M Chain)), L = L₁ ++ L₂ →
      (∀ v ∈ cods L₁, v ∈ dom ++ ecods L L₁) →
      Scoped (dom ++ cods L₁) (edges L₂) →
      Scoped (dom ++ ecods L L₁) ((L₂.filterMap (toStep L)).flatMap TapedStep.glue)
  | [], _, _, _, _ => by simp [Scoped]
  | (j, .base e) :: L₂, L₁, hL, hsub, ⟨hd, hs⟩ => by
    have hcod : cods (L₁ ++ [(j, .base e)]) = cods L₁ ++ e.cod := by
      simp [cods, edges, GBStep.glue, TapeLabel.baseEdge]
    have hecod : ecods L (L₁ ++ [(j, .base e)]) = ecods L L₁ ++ e.cod := by
      simp [ecods, toStep, TapedStep.glue, TapeLabel.baseEdge]
    have ih := scoped_assemble_aux L dom hn hg L₂ (L₁ ++ [(j, .base e)]) (by simp [hL])
      (by
        rw [hcod, hecod]
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · rcases List.mem_append.1 (hsub v hv) with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ (List.mem_append_right _ hv))
      (by rw [hcod, ← List.append_assoc]; exact hs)
    rw [hecod, ← List.append_assoc] at ih
    simp only [List.filterMap_cons, toStep, List.flatMap_cons, TapedStep.glue,
      List.singleton_append]
    refine ⟨fun v hv => lift_mem hsub v
      (hd v (by simpa [GBStep.glue, TapeLabel.baseEdge] using hv)), ?_⟩
    · simpa [TapeLabel.baseEdge] using ih
  | (j, .drop σ v) :: L₂, L₁, hL, hsub, ⟨hd, hs⟩ => by
    have hcod : cods (L₁ ++ [(j, .drop σ v)]) = cods L₁ ++ [σ] := by
      simp [cods, edges, GBStep.glue, TapeLabel.dropEdge]
    have hecod : ecods L (L₁ ++ [(j, .drop σ v)]) =
        ecods L L₁ ++ σ :: (slotGrabs σ L).map Prod.snd := by
      simp only [ecods, List.filterMap_append, List.flatMap_append]
      rw [← cod_transfer (M := M) σ j v (slotGrabs σ L)]
      simp [toStep]
    have ih := scoped_assemble_aux L dom hn hg L₂ (L₁ ++ [(j, .drop σ v)]) (by simp [hL])
      (by
        rw [hcod, hecod]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 (hsub x hx) with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_append_left _ h)
        · simp only [List.mem_singleton] at hx
          subst hx
          simp)
      (by rw [hcod, ← List.append_assoc]; exact hs)
    rw [hecod, ← List.append_assoc] at ih
    simp only [List.filterMap_cons, toStep, List.flatMap_cons]
    rw [TapedExpr.scoped_transfer_iff]
    exact ⟨lift_mem hsub v (hd v (by simp [GBStep.glue, TapeLabel.dropEdge])), ih⟩
  | (j, .grab σ w) :: L₂, L₁, hL, hsub, ⟨hd, hs⟩ => by
    have hcod : cods (L₁ ++ [(j, .grab σ w)]) = cods L₁ ++ [w] := by
      simp [cods, edges, GBStep.glue, TapeLabel.grabEdge]
    have hecod : ecods L (L₁ ++ [(j, .grab σ w)]) = ecods L L₁ := by
      simp [ecods, toStep]
    have hσ : σ ∈ dom ++ cods L₁ := hd σ (by simp [GBStep.glue, TapeLabel.grabEdge])
    have hmemL : ((j, .grab σ w) : Occ M Chain) ∈ L := by rw [hL]; simp
    have hw : w ∈ dom ++ ecods L L₁ := by
      have hds := hg j σ w hmemL
      simp only [dropSlots, List.mem_filterMap] at hds
      obtain ⟨⟨i, st⟩, ho, hst⟩ := hds
      cases st with
      | base e => simp at hst
      | grab τ u => simp at hst
      | drop τ v' =>
        simp only [Option.some.injEq] at hst
        subst hst
        rw [hL, List.mem_append] at ho
        rcases ho with ho | ho
        · refine List.mem_append_right _ (mem_ecods ho (st := .transfer τ i v' (slotGrabs τ L))
            rfl ?_)
          rw [cod_transfer]
          refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(j, w), ?_, rfl⟩)
          simp only [slotGrabs, List.mem_filterMap]
          exact ⟨_, hmemL, by simp⟩
        · rcases List.mem_cons.1 ho with ho | ho
          · cases ho
          · exfalso
            have hn' := hn
            rw [hL, cods, edges, List.map_append, List.flatMap_append, List.map_cons,
              List.flatMap_cons, ← List.append_assoc, ← List.append_assoc] at hn'
            have hτ : τ ∈ (edges L₂).flatMap HyperEdge.cod :=
              List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, ho, rfl⟩,
                by simp [GBStep.glue, TapeLabel.dropEdge]⟩
            exact List.disjoint_of_nodup_append hn'
              (List.mem_append_left _ (by simpa [cods, edges] using hσ)) hτ
    have ih := scoped_assemble_aux L dom hn hg L₂ (L₁ ++ [(j, .grab σ w)]) (by simp [hL])
      (by
        rw [hcod, hecod]
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hsub x hx
        · simp only [List.mem_singleton] at hx
          exact hx ▸ hw)
      (by rw [hcod, ← List.append_assoc]; exact hs)
    rw [hecod] at ih
    simp only [List.filterMap_cons, toStep]
    exact ih


/-- The taped term assembled from a scoped interleaving is well scoped. -/
theorem wellScoped_assemble (L : List (Occ M Chain)) (dom : List UID) (hs : Scoped dom (edges L))
    (hn : (dom ++ cods L).Nodup) (hg : GrabsHaveDrops L) : (assemble L).WellScoped dom := by
  have hnd : (dropSlots L).Nodup := (dropSlots_sublist_cods L).nodup hn.of_append_right
  refine ⟨?_, ?_⟩
  · have := scoped_assemble_aux L dom hn hg L [] rfl (by simp [cods, edges])
      (by simpa [cods, edges] using hs)
    simpa [ecods, assemble, TapedExpr.glue] using this
  · have hp : (assemble L).glue.produced ~ cods L :=
      (glue_edges_perm L hnd hg).flatMap_right HyperEdge.cod
    exact ((hp.append_left dom).nodup_iff).2 hn

/-- Each chain a step of the assembled term touches is the chain of some step of the list. -/
theorem chains_assemble (L : List (Occ M Chain)) :
    ∀ st ∈ assemble L, ∀ c ∈ st.chains, ∃ o ∈ L, o.1 = c := by
  intro st hst c hc
  obtain ⟨⟨j, g⟩, ho, hto⟩ := List.mem_filterMap.1 hst
  cases g with
  | base e =>
    simp only [toStep, Option.some.injEq] at hto
    subst hto
    simp only [TapedStep.chains, List.mem_singleton] at hc
    exact ⟨_, ho, hc.symm⟩
  | grab σ w => simp [toStep] at hto
  | drop σ v =>
    simp only [toStep, Option.some.injEq] at hto
    subst hto
    simp only [TapedStep.chains, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨g, hg, rfl⟩
    · exact ⟨_, ho, rfl⟩
    · simp only [slotGrabs, List.mem_filterMap] at hg
      obtain ⟨⟨i, st'⟩, ho', h⟩ := hg
      cases st' with
      | base e => simp at h
      | drop _ _ => simp at h
      | grab τ u =>
        by_cases hτ : τ = σ
        · simp only [hτ, ite_true, Option.some.injEq] at h
          exact ⟨_, ho', by rw [← h]⟩
        · simp [hτ] at h

variable [DecidableEq Chain]

/-- The cut on chain `j` of the term assembled from a list is the list of steps of `j` in the
list, up to order. The grabs move to the drops of their slots. -/
theorem cut_assemble_perm (L : List (Occ M Chain)) (hnd : (dropSlots L).Nodup)
    (hg : GrabsHaveDrops L) (j : Chain) :
    (assemble L).cut j ~ (L.filter (fun o => decide (o.1 = j))).map Prod.snd := by
  have e : (assemble L).cut j = (assemble L).flatMap (stepCut fun c => decide (c = j)) :=
    List.flatMap_congr fun st _ => cut_eq_stepCut j st
  rw [e]
  exact perm_cut_assemble _ L hnd hg

/-- The steps of a family of partial graphs, each tagged with its chain, chain after
chain. -/
def tagged (chains : List Chain) (cuts : Chain → List (GBStep M)) : List (Occ M Chain) :=
  chains.flatMap fun j => (cuts j).map (fun g => (j, g))

omit [DecidableEq Chain] in
/-- The hyperedges of the tagged steps of a family are the hyperedges of its glue. -/
theorem edges_tagged (chains : List Chain) (cuts : Chain → List (GBStep M)) :
    edges (tagged chains cuts) = (glueCuts chains cuts).edges := by
  simp [edges, tagged, glueCuts, List.map_flatMap, Function.comp_def]

private theorem filter_tagged (cuts : Chain → List (GBStep M)) (j : Chain) :
    ∀ chains : List Chain, chains.Nodup →
      ((tagged chains cuts).filter (fun o => decide (o.1 = j))).map Prod.snd =
        if j ∈ chains then cuts j else []
  | [], _ => by simp [tagged]
  | i :: cs, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := filter_tagged cuts j cs hnd.2
    simp only [tagged, List.flatMap_cons, List.filter_append, List.map_append] at ih ⊢
    rw [ih]
    by_cases hij : i = j
    · subst hij
      simp [List.filter_map, Function.comp_def, hnd.1]
    · have : (List.map (fun g => (i, g)) (cuts i)).filter (fun o => decide (o.1 = j)) = [] := by
        simp [List.filter_map, Function.comp_def, hij]
      rw [this]
      by_cases hj : j ∈ cs <;> simp [hj, Ne.symm hij]

/-- A scoped interleaving of a family of partial graphs: one list of the steps of every
chain, each tagged with its chain, in which each step reads only the domain or nodes
written by an earlier step. -/
def IsScopedInterleaving (chains : List Chain) (cuts : Chain → List (GBStep M)) (dom : List UID)
    (L : List (Occ M Chain)) : Prop :=
  L ~ tagged chains cuts ∧ Scoped dom (edges L)

/-- A family of partial graphs with a scoped interleaving, one producer for each node, and a
drop for each slot it grabs is the family of cuts of a well-scoped taped term, up to
reordering the steps of each cut. -/
theorem cuts_of_scopedInterleaving (chains : List Chain) (cuts : Chain → List (GBStep M))
    (dom : List UID) (hchains : chains.Nodup)
    (hn : (dom ++ (glueCuts chains cuts).produced).Nodup)
    (hgrab : ∀ j ∈ chains, ∀ σ w, GBStep.grab σ w ∈ cuts j →
      ∃ i ∈ chains, ∃ v, GBStep.drop σ v ∈ cuts i)
    {L : List (Occ M Chain)} (hL : IsScopedInterleaving chains cuts dom L) :
    ∃ e : TapedExpr M Chain, e.WellScoped dom ∧ (∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) ∧
      ∀ j ∈ chains, (e.cut j).Perm (cuts j) := by
  have hmem : ∀ o, o ∈ L ↔ o.1 ∈ chains ∧ o.2 ∈ cuts o.1 := by
    intro o
    rw [hL.1.mem_iff]
    simp only [tagged, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨j, hj, g, hg, rfl⟩
      exact ⟨hj, hg⟩
    · rintro ⟨hj, hg⟩
      exact ⟨o.1, hj, o.2, hg, rfl⟩
  have hcods : cods L ~ (glueCuts chains cuts).produced := by
    have := (hL.1.map (fun o => o.2.glue)).flatMap_right HyperEdge.cod
    simpa only [cods, edges, Hypergraph.produced, ← edges_tagged] using this
  have hn' : (dom ++ cods L).Nodup := ((hcods.append_left dom).nodup_iff).2 hn
  have hg : GrabsHaveDrops L := by
    intro i σ w ho
    obtain ⟨hi, hc⟩ := (hmem _).1 ho
    obtain ⟨i', hi', v, hv⟩ := hgrab i hi σ w hc
    simp only [dropSlots, List.mem_filterMap]
    exact ⟨(i', .drop σ v), (hmem _).2 ⟨hi', hv⟩, rfl⟩
  have hnd : (dropSlots L).Nodup := (dropSlots_sublist_cods L).nodup hn'.of_append_right
  refine ⟨assemble L, wellScoped_assemble L dom hL.2 hn' hg, ?_, fun j hj => ?_⟩
  · intro st hst c hc
    obtain ⟨o, ho, rfl⟩ := chains_assemble L st hst c hc
    exact ((hmem o).1 ho).1
  · refine (cut_assemble_perm L hnd hg j).trans ?_
    have := (((hL.1.filter (fun o => decide (o.1 = j))).map Prod.snd))
    rw [filter_tagged cuts j chains hchains] at this
    simpa [hj] using this

/-- A family whose glue, read chain after chain in the listed order, is scoped is the family
of cuts of a well-scoped taped term, up to reordering the steps of each cut. The chains in
their listed order form the scoped interleaving. Two chains that pass values one way, from
the first to the second, are the case `cutsTie` of `para/algebra/CutsTie.lean` proves for the
morphisms. -/
theorem partialGraphsAreCuts_of_scoped_glue (chains : List Chain)
    (cuts : Chain → List (GBStep M)) (dom : List UID) (hchains : chains.Nodup)
    (hn : (dom ++ (glueCuts chains cuts).produced).Nodup)
    (hgrab : ∀ j ∈ chains, ∀ σ w, GBStep.grab σ w ∈ cuts j →
      ∃ i ∈ chains, ∃ v, GBStep.drop σ v ∈ cuts i)
    (hs : Scoped dom (glueCuts chains cuts).edges) :
    ∃ e : TapedExpr M Chain, e.WellScoped dom ∧ (∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) ∧
      ∀ j ∈ chains, (e.cut j).Perm (cuts j) :=
  cuts_of_scopedInterleaving chains cuts dom hchains hn hgrab
    ⟨List.Perm.refl _, by rw [edges_tagged]; exact hs⟩

/-- The steps of a taped step, each tagged with its chain. -/
def tagStep : TapedStep M Chain → List (Occ M Chain)
  | .base c e => [(c, .base e)]
  | .transfer σ s v gs => (s, .drop σ v) :: gs.map (fun g => (g.1, .grab σ g.2))

omit [DecidableEq Chain] in
private theorem edges_tagStep (st : TapedStep M Chain) : edges (tagStep st) = st.glue := by
  cases st <;> simp [edges, tagStep, TapedStep.glue, GBStep.glue, Function.comp_def]

private theorem filter_tagStep (j : Chain) (st : TapedStep M Chain) :
    ((tagStep st).filter (fun o => decide (o.1 = j))).map Prod.snd = st.cut j := by
  cases st with
  | base c e => by_cases h : c = j <;> simp [tagStep, TapedStep.cut, h]
  | transfer σ s v gs =>
    by_cases h : s = j <;>
      simp [tagStep, TapedStep.cut, h, List.filter_map, Function.comp_def]

/-- A family that is the family of cuts of a well-scoped taped term, up to reordering the
steps of each cut, has a scoped interleaving: the steps of the term in its order, each
transfer read as its drop followed by its grabs. -/
theorem scopedInterleaving_of_wellScoped (chains : List Chain)
    (cuts : Chain → List (GBStep M)) (dom : List UID) (hchains : chains.Nodup)
    (e : TapedExpr M Chain) (he : e.WellScoped dom)
    (hc : ∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) (hcut : ∀ j ∈ chains, (e.cut j).Perm (cuts j)) :
    ∃ L, IsScopedInterleaving chains cuts dom L := by
  let L := e.flatMap tagStep
  have hedges : edges L = e.glue.edges := by
    simp only [L, edges, List.map_flatMap, TapedExpr.glue]
    exact List.flatMap_congr fun st _ => edges_tagStep st
  have hfilter : ∀ j, (L.filter (fun o => decide (o.1 = j))).map Prod.snd = e.cut j := by
    intro j
    simp only [L, List.filter_flatMap, List.map_flatMap, TapedExpr.cut]
    exact List.flatMap_congr fun st _ => filter_tagStep j st
  have hchainsL : ∀ o ∈ L, o.1 ∈ chains := by
    intro o ho
    obtain ⟨st, hst, ho⟩ := List.mem_flatMap.1 ho
    refine hc st hst o.1 ?_
    cases st with
    | base c e =>
      simp only [tagStep, List.mem_singleton] at ho
      simp [ho, TapedStep.chains]
    | transfer σ s v gs =>
      simp only [tagStep, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨g, hg, rfl⟩
      · simp [TapedStep.chains]
      · simp only [TapedStep.chains, List.mem_cons, List.mem_map]
        exact Or.inr ⟨g, hg, rfl⟩
  refine ⟨L, ?_, by rw [hedges]; exact he.1⟩
  have hgroup : chains.flatMap (fun j => L.filter (fun o => (some o.1 : Option Chain) = some j))
      ~ L := perm_flatMap_filter (fun o => some o.1) chains L hchains
        (fun o ho => ⟨o.1, hchainsL o ho, rfl⟩)
  refine hgroup.symm.trans (List.Perm.flatMap_left _ fun j hj => ?_)
  have hfj : L.filter (fun o => (some o.1 : Option Chain) = some j) =
      ((L.filter (fun o => decide (o.1 = j))).map Prod.snd).map (fun g => (j, g)) := by
    rw [List.map_map]
    have : ∀ o ∈ L.filter (fun o => decide (o.1 = j)), ((fun g => (j, g)) ∘ Prod.snd) o = o := by
      intro o ho
      simp only [List.mem_filter, decide_eq_true_eq] at ho
      exact Prod.ext ho.2.symm rfl
    rw [List.map_congr_left this, List.map_id']
    simp
  rw [hfj, hfilter j]
  exact (hcut j hj).map _

/-- The topological sort that `PartialGraphsAreCutsConjecture` needs: a family of partial
graphs whose glue is acyclic, gives each node one producer, and reads from outside only the
nodes of `dom` has a scoped interleaving. `acyclicGlueHasScopedInterleaving` proves it. -/
def AcyclicGlueHasScopedInterleaving (M Chain : Type*) [DecidableEq Chain] : Prop :=
  ∀ (chains : List Chain) (cuts : Chain → List (GBStep M)) (dom : List UID),
    chains.Nodup →
    (dom ++ (glueCuts chains cuts).produced).Nodup →
    (∀ v ∈ (glueCuts chains cuts).consumed, v ∈ dom ∨ v ∈ (glueCuts chains cuts).produced) →
    (glueCuts chains cuts).Acyclic →
    ∃ L, IsScopedInterleaving chains cuts dom L

/-- `PartialGraphsAreCutsConjecture`, the statement up to reordering the steps of each cut,
follows from the topological sort. -/
theorem partialGraphsAreCuts_of_topologicalSort (h : AcyclicGlueHasScopedInterleaving M Chain) :
    PartialGraphsAreCutsConjecture M Chain := by
  intro chains cuts dom hchains hn hcons hgrab hacyc
  obtain ⟨L, hL⟩ := h chains cuts dom hchains hn hcons hacyc
  exact cuts_of_scopedInterleaving chains cuts dom hchains hn hgrab hL

end Scoped

section TopologicalSort

variable {L : Type*}

/-- A hypergraph whose hyperedges are among those of an acyclic hypergraph is acyclic. -/
theorem acyclic_of_subset {g h : Hypergraph L} (hsub : ∀ e ∈ h.edges, e ∈ g.edges)
    (hg : g.Acyclic) : h.Acyclic := fun a ha =>
  hg a (Relation.TransGen.mono (fun _ _ hd => ⟨hsub _ hd.1, hsub _ hd.2.1, hd.2.2⟩) a a ha)

/-- An acyclic list of hyperedges that is not empty has a hyperedge that no hyperedge of
the list feeds. -/
theorem exists_source (E : List (HyperEdge L)) (hE : E ≠ [])
    (hacyc : (Hypergraph.mk [] [] E).Acyclic) : ∃ a ∈ E, ∀ b ∈ E, ¬ b.Feeds a := by
  have : Finite {a // a ∈ E} := (List.finite_toSet E).to_subtype
  let r : {a // a ∈ E} → {a // a ∈ E} → Prop :=
    Relation.TransGen (fun x y => x.1.Feeds y.1)
  have : IsTrans _ r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl r := ⟨fun x hx => hacyc x.1
    (Relation.TransGen.lift (p := Hypergraph.Depends (Hypergraph.mk [] [] E)) Subtype.val
      (fun a b h => ⟨a.2, b.2, h⟩) x x hx)⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨E.head hE, List.head_mem hE⟩, trivial⟩
  exact ⟨m.1, m.2, fun b hb hf => hm ⟨b, hb⟩ trivial (Relation.TransGen.single hf)⟩

end TopologicalSort

open Classical in
/-- A topological sort. A list of tagged steps whose hyperedges are acyclic, and whose
every step reads only nodes of `A` or nodes some step of the list writes, has an order in
which it is scoped by `A`. -/
theorem exists_scoped_perm : ∀ (n : ℕ) (A : List UID) (R : List (Occ M Chain)), R.length = n →
    (∀ o ∈ R, ∀ v ∈ o.2.glue.dom, v ∈ A ∨ ∃ o' ∈ R, v ∈ o'.2.glue.cod) →
    (Hypergraph.mk [] [] (edges R)).Acyclic → ∃ L, L ~ R ∧ Scoped A (edges L)
  | 0, A, R, hn, _, _ => ⟨[], by simp_all [List.length_eq_zero_iff], trivial⟩
  | n + 1, A, R, hn, hcons, hacyc => by
    have hne : edges R ≠ [] := by
      intro h
      simp only [edges, List.map_eq_nil_iff] at h
      simp [h] at hn
    obtain ⟨a, ha, hsrc⟩ := exists_source (edges R) hne hacyc
    obtain ⟨o, ho, rfl⟩ : ∃ o ∈ R, o.2.glue = a := by simpa [edges] using ha
    have hdom : ∀ v ∈ o.2.glue.dom, v ∈ A := by
      intro v hv
      rcases hcons o ho v hv with h | ⟨o', ho', hv'⟩
      · exact h
      · exact absurd ⟨v, hv', hv⟩ (hsrc _ (List.mem_map_of_mem ho'))
    obtain ⟨L', hL', hs'⟩ := exists_scoped_perm n (A ++ o.2.glue.cod) (R.erase o)
      (by rw [List.length_erase_of_mem ho]; omega)
      (by
        intro o'' ho'' v hv
        rcases hcons o'' (List.mem_of_mem_erase ho'') v hv with h | ⟨o', ho', hv'⟩
        · exact Or.inl (List.mem_append_left _ h)
        · by_cases he : o' = o
          · subst he
            exact Or.inl (List.mem_append_right _ hv')
          · exact Or.inr ⟨o', (List.mem_erase_of_ne he).2 ho', hv'⟩)
      (acyclic_of_subset (fun e he => by
        simp only [edges, List.mem_map] at he ⊢
        obtain ⟨o', ho', rfl⟩ := he
        exact ⟨o', List.mem_of_mem_erase ho', rfl⟩) hacyc)
    exact ⟨o :: L', (hL'.cons o).trans (List.perm_cons_erase ho).symm, hdom, hs'⟩

/-- An acyclic glue has a scoped interleaving, by the topological sort `exists_scoped_perm`. -/
theorem acyclicGlueHasScopedInterleaving [DecidableEq Chain] :
    AcyclicGlueHasScopedInterleaving M Chain := by
  intro chains cuts dom _ _ hcons hacyc
  obtain ⟨L, hL, hs⟩ := exists_scoped_perm _ dom (tagged chains cuts) rfl
    (by
      intro o ho v hv
      have hvc : v ∈ (glueCuts chains cuts).consumed := by
        simp only [Hypergraph.consumed, ← edges_tagged, List.mem_flatMap]
        exact ⟨_, List.mem_map_of_mem ho, hv⟩
      rcases hcons v hvc with h | h
      · exact Or.inl h
      · simp only [Hypergraph.produced, ← edges_tagged, edges, List.mem_flatMap,
          List.mem_map] at h
        obtain ⟨_, ⟨o', ho', rfl⟩, hv'⟩ := h
        exact Or.inr ⟨o', ho', hv'⟩)
    ((Hypergraph.acyclic_congr (by simp [edges_tagged, glueCuts])).1 hacyc)
  exact ⟨L, hL, hs⟩

/-- `PartialGraphsAreCutsConjecture` holds: a family of partial graphs whose glue is
acyclic, gives each node one producer, reads from outside only the nodes of `dom`, and
drops every slot it grabs is the family of cuts of a well-scoped taped term, up to
reordering the steps of each cut. The order of the steps within each cut is discarded, and
no hypothesis asks that a cut list its steps in an order consistent with the glue, so each
partial graph is read as the bag of steps of its chain. -/
theorem partialGraphsAreCuts [DecidableEq Chain] : PartialGraphsAreCutsConjecture M Chain :=
  partialGraphsAreCuts_of_topologicalSort acyclicGlueHasScopedInterleaving

/-- The step `b` of an assembled term precedes the step `b'` when the two differ and a
grab-drop step of `b` either feeds a grab-drop step of `b'` or stands before it in the cut of
their common chain. The steps of a term are its base steps and its transfers, each transfer
holding a drop and every grab of its slot. -/
def StepPrecedes (cuts : Chain → List (GBStep M)) (b b' : TapedStep M Chain) : Prop :=
  b ≠ b' ∧ ∃ o ∈ tagStep b, ∃ o' ∈ tagStep b',
    o.2.glue.Feeds o'.2.glue ∨ (o.1 = o'.1 ∧ [o.2, o'.2].Sublist (cuts o.1))

/-- A conjecture: the version of `PartialGraphsAreCutsConjecture` that keeps the order of each
cut. Its hypotheses add two conditions to those of `PartialGraphsAreCutsConjecture`. No chain
lists a grab of a slot before its own drop of that slot. The relation `StepPrecedes` on the
steps of the term assembled from the family, which joins the dataflow to the order of each
cut, is acyclic. The conclusion is a well-scoped taped term whose cut on each chain is that
chain's grab-drop expression exactly. The relation is taken between the steps of the term,
so that a drop and its grabs count as one step. Acyclicity of the union of the dataflow and
the order of each cut, read on the grab-drop steps, does not suffice. The chain `0` listing
a drop of `σ` and then a base step `a`, and the chain `1` listing a base step `b` fed by `a`
and then a grab of `σ`, give such an acyclic union, and no term has these cuts, since the
transfer of `σ` would stand both before `a` and after `b`. -/
def PartialGraphsAreCutsInOrder (M Chain : Type*) [DecidableEq Chain] : Prop :=
  ∀ (chains : List Chain) (cuts : Chain → List (GBStep M)) (dom : List UID),
    chains.Nodup →
    (dom ++ (glueCuts chains cuts).produced).Nodup →
    (∀ v ∈ (glueCuts chains cuts).consumed, v ∈ dom ∨ v ∈ (glueCuts chains cuts).produced) →
    (∀ j ∈ chains, ∀ σ w, GBStep.grab σ w ∈ cuts j →
      ∃ i ∈ chains, ∃ v, GBStep.drop σ v ∈ cuts i) →
    (∀ j ∈ chains, ∀ σ v w, ¬ [GBStep.grab σ w, GBStep.drop σ v].Sublist (cuts j)) →
    (glueCuts chains cuts).Acyclic →
    (∀ b, ¬ Relation.TransGen (fun b b' => b ∈ assemble (tagged chains cuts) ∧
      b' ∈ assemble (tagged chains cuts) ∧ StepPrecedes cuts b b') b b) →
    ∃ e : TapedExpr M Chain, e.WellScoped dom ∧ (∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) ∧
      ∀ j ∈ chains, e.cut j = cuts j

end PartialCuts

end LeanNCD
