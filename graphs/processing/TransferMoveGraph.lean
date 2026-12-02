/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import graphs.processing.TransferReadings
import Mathlib.Logic.Equiv.Basic

/-!
# The transfer move on the hypergraph of a taped term

The authors ruled on 2026-11-26 that the transfer move, which runs a morphism shared by two
chains on the chain `s` before a transfer or on the chain `t` after it, is "the same as
saying the unified graph is the same". `para/algebra/TransferMove.lean` states the move on
the morphisms of the heterogeneous taped category. This file states it on the hypergraph
model `TapedExpr` of `graphs/processing/TransferReadings.lean`.

`TapedExpr.glue` keeps the drop and the grab of a transfer as hyperedges, so the move changes
the glue as a list of hyperedges. The unified graph of the ruling contracts every transfer
into one wire. `TapedExpr.unified` computes it: it drops the drop and the grab hyperedges and
renames each node a grab writes to the node its drop read.

`TapedExpr.unified_move` states the ruling in any context `pre` and `post`: the unified graphs
of `pre ++ moveBefore ++ post` and `pre ++ moveAfter ++ post` are equal up to a renaming of
the node UIDs, the swap of the node that leaves the transferred morphism on one side with the
node the transfer writes on the other, when these nodes are fresh for `pre` and the internal
node is fresh for `post`. `TapedExpr.RenamingEquiv` is the renaming-equivalence of lists of
hyperedges, by a bijection of the node UIDs. The proof rests on `TapedExpr.unifiedAux_comp`:
the unified graph commutes with a renaming of the nodes. `TapedExpr.cut_move_source` and
`TapedExpr.cut_move_target` show, in any context, which step moved: the morphism leaves the
cut of the source chain and enters the cut of the target chain.

A `TapedExpr` carries no chain functors. A base step on any chain is labelled by an element of
`M`, so every morphism exists on every chain, and the condition $F_s(g) = F_t(g)$ of the move
holds by taking the same label on both chains.
-/

namespace LeanNCD

namespace TapedExpr

variable {M Chain : Type*}

/-- The unified graph built so far, with `ρ` the renaming of the nodes written by the grabs
seen so far to the nodes their drops read. A base step is renamed by `ρ`. A transfer adds
its grabs to the renaming and leaves no hyperedge. -/
def unifiedAux : (UID → UID) → TapedExpr M Chain → List (HyperEdge M)
  | _, [] => []
  | ρ, .base _ e :: rest => ⟨e.uid, e.label, e.dom.map ρ, e.cod.map ρ⟩ :: unifiedAux ρ rest
  | ρ, .transfer _ _ v gs :: rest =>
      unifiedAux (fun x => if x ∈ gs.map Prod.snd then ρ v else ρ x) rest

/-- The unified graph of a taped term: the hyperedges of its base steps, with every transfer
contracted into one wire. -/
def unified (e : TapedExpr M Chain) : List (HyperEdge M) := unifiedAux id e

/-- The term that runs the morphism `m` on the chain `s`, from the node `u` to the node `v`,
and then transfers `v` through the slot `σ` to the node `w` of the chain `t`. -/
def moveBefore (s t : Chain) (x : UID) (m : M) (u v w σ : UID) : TapedExpr M Chain :=
  [.base s ⟨x, m, [u], [v]⟩, .transfer σ s v [(t, w)]]

/-- The term that transfers `u` through the slot `σ` from the chain `s` to the node `v` of the
chain `t`, and then runs the morphism `m` on the chain `t`, from `v` to `w`. One transfer move
relates it to `moveBefore`. -/
def moveAfter (s t : Chain) (x : UID) (m : M) (u v w σ : UID) : TapedExpr M Chain :=
  [.transfer σ s u [(t, v)], .base t ⟨x, m, [v], [w]⟩]

/-- The unified graph of `moveBefore` is the morphism `m` from `u` to `v`. -/
theorem unified_moveBefore (s t : Chain) (x : UID) (m : M) (u v w σ : UID) :
    (moveBefore s t x m u v w σ).unified = [⟨x, m, [u], [v]⟩] := rfl

/-- The unified graph of `moveAfter` is the morphism `m` from `u` to `w`, when the node `v`
it grabs is not `u`. It is the unified graph of `moveBefore` with the node that leaves `m`
renamed from `v` to `w`. -/
theorem unified_moveAfter (s t : Chain) (x : UID) (m : M) (u v w σ : UID) (hvw : w ≠ v) :
    (moveAfter s t x m u v w σ).unified = [⟨x, m, [u], [w]⟩] := by
  simp [moveAfter, unified, unifiedAux, hvw]

/-- The nodes a step reads or writes. A transfer reads the node of its drop and writes the
nodes of its grabs. -/
def stepNodes : TapedStep M Chain → List UID
  | .base _ e => e.dom ++ e.cod
  | .transfer _ _ v gs => v :: gs.map Prod.snd

/-- The nodes a taped term reads or writes. -/
def nodes (e : TapedExpr M Chain) : List UID := e.flatMap stepNodes

/-- The renaming that `unifiedAux` reaches after the term `e`, starting from `ρ`. -/
def renamingAfter : (UID → UID) → TapedExpr M Chain → UID → UID
  | ρ, [] => ρ
  | ρ, .base _ _ :: rest => renamingAfter ρ rest
  | ρ, .transfer _ _ v gs :: rest =>
      renamingAfter (fun x => if x ∈ gs.map Prod.snd then ρ v else ρ x) rest

/-- The unified graph of a concatenation is the unified graph of the first term followed by
the unified graph of the second, read through the renaming the first term reaches. -/
theorem unifiedAux_append (ρ : UID → UID) (a b : TapedExpr M Chain) :
    unifiedAux ρ (a ++ b) = unifiedAux ρ a ++ unifiedAux (renamingAfter ρ a) b := by
  induction a generalizing ρ with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | base c e => simp [unifiedAux, renamingAfter, ih]
    | transfer σ s v gs => simp [unifiedAux, renamingAfter, ih]

/-- The unified graph depends on the renaming only at the nodes of the term. -/
theorem unifiedAux_congr (ρ₁ ρ₂ : UID → UID) (e : TapedExpr M Chain)
    (h : ∀ y ∈ nodes e, ρ₁ y = ρ₂ y) : unifiedAux ρ₁ e = unifiedAux ρ₂ e := by
  induction e generalizing ρ₁ ρ₂ with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | base c e =>
      simp only [nodes, List.flatMap_cons, stepNodes, List.mem_append] at h
      simp only [unifiedAux, List.cons.injEq]
      refine ⟨?_, ih _ _ (fun y hy => h y (Or.inr hy))⟩
      congr 1
      · exact List.map_congr_left (fun y hy => h y (Or.inl (Or.inl hy)))
      · exact List.map_congr_left (fun y hy => h y (Or.inl (Or.inr hy)))
    | transfer σ s v gs =>
      simp only [nodes, List.flatMap_cons, stepNodes, List.mem_append, List.mem_cons] at h
      simp only [unifiedAux]
      apply ih
      intro y hy
      have hv := h v (Or.inl (Or.inl rfl))
      split_ifs
      · exact hv
      · exact h y (Or.inr hy)

/-- A renaming applied to the nodes of a hyperedge. -/
def renameEdge (π : UID → UID) (e : HyperEdge M) : HyperEdge M :=
  ⟨e.uid, e.label, e.dom.map π, e.cod.map π⟩

/-- `unifiedAux` commutes with a renaming of the nodes: renaming the output is renaming the
renaming. -/
theorem unifiedAux_comp (π ρ : UID → UID) (e : TapedExpr M Chain) :
    unifiedAux (π ∘ ρ) e = (unifiedAux ρ e).map (renameEdge π) := by
  induction e generalizing ρ with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | base c e => simp [unifiedAux, ih, renameEdge, List.map_map]
    | transfer σ s v gs =>
      simp only [unifiedAux]
      rw [← ih]
      congr 1
      funext x
      simp only [Function.comp]
      split_ifs <;> rfl

/-- Two lists of hyperedges are renaming-equivalent when a bijection of the node UIDs carries
the second to the first. Hyperedge UIDs and labels are kept. -/
def RenamingEquiv (es es' : List (HyperEdge M)) : Prop :=
  ∃ π : Equiv.Perm UID, es = es'.map (renameEdge π)

theorem renameEdge_id (e : HyperEdge M) : renameEdge id e = e := by
  cases e; simp [renameEdge]

theorem RenamingEquiv.refl (es : List (HyperEdge M)) : RenamingEquiv es es :=
  ⟨Equiv.refl _, by
    change es = es.map (renameEdge id)
    simp [funext renameEdge_id]⟩

theorem RenamingEquiv.symm {es es' : List (HyperEdge M)} (h : RenamingEquiv es es') :
    RenamingEquiv es' es := by
  obtain ⟨π, rfl⟩ := h
  exact ⟨π.symm, by simp [renameEdge, List.map_map, Function.comp_def]⟩

theorem RenamingEquiv.trans {es es' es'' : List (HyperEdge M)} (h : RenamingEquiv es es')
    (h' : RenamingEquiv es' es'') : RenamingEquiv es es'' := by
  obtain ⟨π, rfl⟩ := h
  obtain ⟨π', rfl⟩ := h'
  exact ⟨π'.trans π, by simp [renameEdge, List.map_map, Function.comp_def]⟩

/-- A renaming that fixes the node `z` and sends no other node to `z` keeps both properties
after a term in which `z` does not occur. -/
theorem renamingAfter_fixes (z : UID) (ρ : UID → UID) (e : TapedExpr M Chain) (hz : z ∉ nodes e)
    (h₁ : ρ z = z) (h₂ : ∀ y, y ≠ z → ρ y ≠ z) :
    renamingAfter ρ e z = z ∧ ∀ y, y ≠ z → renamingAfter ρ e y ≠ z := by
  induction e generalizing ρ with
  | nil => exact ⟨h₁, h₂⟩
  | cons st rest ih =>
    cases st with
    | base c e =>
      simp only [nodes, List.flatMap_cons, List.mem_append, not_or] at hz
      exact ih ρ hz.2 h₁ h₂
    | transfer σ s v gs =>
      simp only [nodes, List.flatMap_cons, List.mem_append, not_or, stepNodes,
        List.mem_cons] at hz
      obtain ⟨⟨hzv, hzg⟩, hz⟩ := hz
      refine ih _ hz ?_ ?_
      · simp [hzg, h₁]
      · intro y hy
        split_ifs
        · exact h₂ v (Ne.symm hzv)
        · exact h₂ y hy

/-- The symbolic transfer rule keeps the unified graph, in any context. In `pre ++ moveBefore
++ post` the morphism `m` runs on the chain `s` from `u` to `v` and the transfer writes `w`;
in `pre ++ moveAfter ++ post` the transfer writes `v` and `m` runs on the chain `t` from `v`
to `w`. The two unified graphs are equal up to the swap of `v` and `w`, when `u`, `v` and
`w` are distinct, `v` and `w` do not occur in `pre`, and `v` does not occur in `post`. -/
theorem unified_move (pre post : TapedExpr M Chain) (s t : Chain) (x : UID) (m : M)
    (u v w σ : UID) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hvpre : v ∉ nodes pre)
    (hwpre : w ∉ nodes pre) (hvpost : v ∉ nodes post) :
    unified (pre ++ moveBefore s t x m u v w σ ++ post) =
      (unified (pre ++ moveAfter s t x m u v w σ ++ post)).map
        (renameEdge (Equiv.swap w v)) := by
  set ρ := renamingAfter id pre with hρ
  obtain ⟨hρw, hρw'⟩ := renamingAfter_fixes w id pre hwpre rfl (fun y hy => hy)
  obtain ⟨hρv, hρv'⟩ := renamingAfter_fixes v id pre hvpre rfl (fun y hy => hy)
  rw [← hρ] at hρw hρw' hρv hρv'
  have hpre : (unifiedAux id pre).map (renameEdge (Equiv.swap w v)) = unifiedAux id pre := by
    rw [← unifiedAux_comp]
    apply unifiedAux_congr
    intro y hy
    have h1 : y ≠ w := fun h => hwpre (h ▸ hy)
    have h2 : y ≠ v := fun h => hvpre (h ▸ hy)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hu1 : ρ u ≠ w := hρw' u huw
  have hu2 : ρ u ≠ v := hρv' u huv
  simp only [unified, List.append_assoc, unifiedAux_append, moveBefore, moveAfter,
    List.cons_append, List.nil_append, unifiedAux, List.map_append, hpre, List.map_cons,
    renameEdge, List.map_nil, ← hρ]
  have hwv : w ≠ v := hvw.symm
  rw [← unifiedAux_comp]
  simp only [List.mem_singleton, ite_true, hwv, ite_false, hρw, hρv, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hu1 hu2, List.append_cancel_left_eq, List.cons.injEq, true_and]
  apply unifiedAux_congr
  intro y hy
  have hyv : y ≠ v := fun h => hvpost (h ▸ hy)
  simp only [Function.comp, hyv, ite_false]
  by_cases hyw : y = w
  · subst hyw
    simp [hρw]
  · simp [hyw, Equiv.swap_apply_of_ne_of_ne (hρw' y hyw) (hρv' y hyv)]

/-- The symbolic transfer rule is the statement that the unified graph is the same: in any
context, the two sides of one move have renaming-equivalent unified graphs. -/
theorem unified_move_renamingEquiv (pre post : TapedExpr M Chain) (s t : Chain) (x : UID)
    (m : M) (u v w σ : UID) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (hvpre : v ∉ nodes pre)
    (hwpre : w ∉ nodes pre) (hvpost : v ∉ nodes post) :
    RenamingEquiv (unified (pre ++ moveBefore s t x m u v w σ ++ post))
      (unified (pre ++ moveAfter s t x m u v w σ ++ post)) :=
  ⟨_, unified_move pre post s t x m u v w σ huv huw hvw hvpre hwpre hvpost⟩

variable [DecidableEq Chain]

/-- The cut of `moveBefore` on the source chain is the morphism followed by the drop. -/
theorem cut_moveBefore_source {s t : Chain} (hst : s ≠ t) (x : UID) (m : M) (u v w σ : UID) :
    (moveBefore s t x m u v w σ).cut s = [.base ⟨x, m, [u], [v]⟩, .drop σ v] := by
  simp [moveBefore, TapedExpr.cut, TapedStep.cut, hst.symm, List.filter]

/-- The cut of `moveAfter` on the source chain is the drop alone. -/
theorem cut_moveAfter_source {s t : Chain} (hst : s ≠ t) (x : UID) (m : M) (u v w σ : UID) :
    (moveAfter s t x m u v w σ).cut s = [.drop σ u] := by
  simp [moveAfter, TapedExpr.cut, TapedStep.cut, hst.symm, List.filter]

/-- The cut of `moveBefore` on the target chain is the grab alone. -/
theorem cut_moveBefore_target {s t : Chain} (hst : s ≠ t) (x : UID) (m : M) (u v w σ : UID) :
    (moveBefore s t x m u v w σ).cut t = [.grab σ w] := by
  simp [moveBefore, TapedExpr.cut, TapedStep.cut, hst, List.filter]

/-- The cut of `moveAfter` on the target chain is the grab followed by the morphism. -/
theorem cut_moveAfter_target {s t : Chain} (hst : s ≠ t) (x : UID) (m : M) (u v w σ : UID) :
    (moveAfter s t x m u v w σ).cut t = [.grab σ v, .base ⟨x, m, [v], [w]⟩] := by
  simp [moveAfter, TapedExpr.cut, TapedStep.cut, hst, List.filter]

/-- The cut of a term in context is the cut of the context around the cut of the term. -/
theorem cut_append_append (j : Chain) (pre e post : TapedExpr M Chain) :
    (pre ++ e ++ post).cut j = pre.cut j ++ e.cut j ++ post.cut j := by
  simp [TapedExpr.cut, List.flatMap_append]

/-- In any context, the move takes the morphism `m` out of the cut of the source chain: before
the move the source chain runs `m` and drops its output, after the move it drops the input. -/
theorem cut_move_source {s t : Chain} (hst : s ≠ t) (pre post : TapedExpr M Chain) (x : UID)
    (m : M) (u v w σ : UID) :
    (pre ++ moveBefore s t x m u v w σ ++ post).cut s =
        pre.cut s ++ [.base ⟨x, m, [u], [v]⟩, .drop σ v] ++ post.cut s ∧
      (pre ++ moveAfter s t x m u v w σ ++ post).cut s =
        pre.cut s ++ [.drop σ u] ++ post.cut s := by
  rw [cut_append_append, cut_append_append, cut_moveBefore_source hst, cut_moveAfter_source hst]
  exact ⟨rfl, rfl⟩

/-- In any context, the move puts the morphism `m` into the cut of the target chain: before
the move the target chain only grabs, after the move it grabs and runs `m`. -/
theorem cut_move_target {s t : Chain} (hst : s ≠ t) (pre post : TapedExpr M Chain) (x : UID)
    (m : M) (u v w σ : UID) :
    (pre ++ moveBefore s t x m u v w σ ++ post).cut t = pre.cut t ++ [.grab σ w] ++ post.cut t ∧
      (pre ++ moveAfter s t x m u v w σ ++ post).cut t =
        pre.cut t ++ [.grab σ v, .base ⟨x, m, [v], [w]⟩] ++ post.cut t := by
  rw [cut_append_append, cut_append_append, cut_moveBefore_target hst, cut_moveAfter_target hst]
  exact ⟨rfl, rfl⟩

/-- The move changes the cut on the source chain: before the move it holds the morphism and
the drop, after the move only the drop. A corollary of `cut_moveBefore_source` and
`cut_moveAfter_source`. -/
theorem cut_moveBefore_ne_source {s t : Chain} (hst : s ≠ t) (x : UID) (m : M)
    (u v w σ : UID) (v' w' : UID) :
    (moveBefore s t x m u v w σ).cut s ≠ (moveAfter s t x m u v' w' σ).cut s := by
  rw [cut_moveBefore_source hst, cut_moveAfter_source hst]
  simp

/-- The move changes the cut on the target chain: before the move it holds only the grab,
after the move the grab and the morphism. A corollary of `cut_moveBefore_target` and
`cut_moveAfter_target`. -/
theorem cut_moveBefore_ne_target {s t : Chain} (hst : s ≠ t) (x : UID) (m : M)
    (u v w σ : UID) (v' w' : UID) :
    (moveBefore s t x m u v w σ).cut t ≠ (moveAfter s t x m u v' w' σ).cut t := by
  rw [cut_moveBefore_target hst, cut_moveAfter_target hst]
  simp

end TapedExpr

end LeanNCD
