/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.Taped

/-!
# The heterogeneous taped category

The heterogeneous taped category of *Models are Morphisms*
(the paper and the paper, Definition
"Heterogenous Taped Category") is the free taped category in which a transfer from `P` on
the chain `s` to `Q` on the chain `t` exists when `F s` and `F t` send `P` and `Q` to the
same object of the target category. the diagram library has no separate class for it. Its
`MultiCategory` holds rows of any categories and checks nothing about the transfers.

`HeterogeneousTaped F` is the free construction, and it needs only monoidal chains. The
heterogeneous taped category of the authors' ruling of 2026-11-26 is `HTC` in
`para/data_structure/HTC.lean`. It asks for symmetric monoidal chains and target and for
functors that preserve the braiding, and it is the free construction modulo the naturality of
the chainwise braiding at transfers. The free construction is not braided by the chainwise
braiding, by `free_heterogeneous_not_braided` of that file.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
variable {D : Type u'} [Category.{v'} D]

/-- The transfers of the heterogeneous taped category. A transfer of `P` on the chain `s`
to `Q` on the chain `t` is permitted when $F_s(P) = F_t(Q)$, which the paper states as
"ensuring the object is shared in the target category". The paper writes
$P_t \in \mathrm{Ob}\,\mathcal{C}_s$, and the condition requires
$P_t \in \mathrm{Ob}\,\mathcal{C}_t$, which is the type used here. -/
def heterogeneousLink (F : ∀ i, C i ⥤ D) : ∀ s t : I, C s → C t → Prop :=
  fun s t P Q => (F s).obj P = (F t).obj Q

/-- The heterogeneous taped category $\boxtimes_{i \in I} (\mathcal{C}_i, F_i)$ over the
target category `D`, with the functors `F i : C i ⥤ D`. -/
abbrev HeterogeneousTaped [DecidableEq I] [∀ i, MonoidalCategory (C i)] (F : ∀ i, C i ⥤ D) :=
  FreeTapedCategory C (heterogeneousLink F)

namespace HeterogeneousTaped

variable [DecidableEq I] [∀ i, MonoidalCategory (C i)]

/-- The transfer $\tau(P_s, P_t)^s_t$ of the slot `α`, given the equality
$F_s(P_s) = F_t(P_t)$ in the target category. -/
def transfer (F : ∀ i, C i ⥤ D) (α : UID) {s t : I} (P : C s) (Q : C t)
    (h : (F s).obj P = (F t).obj Q) :
    (⟨onChain s P⟩ : HeterogeneousTaped F) ⟶ ⟨onChain t Q⟩ :=
  FreeTapedCategory.transfer α s t P Q h

end HeterogeneousTaped

/-- The taped category is the heterogeneous taped category with every chain holding `C`
and every functor the identity, once its condition $s \neq t$ on a transfer is forgotten.
This functor is the identity on base morphisms and transfers. -/
def Taped.toHeterogeneous (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    Taped I C ⥤ HeterogeneousTaped (fun _ : I => 𝟭 C) :=
  FreeTapedCategory.linkMap (fun _ _ _ _ h => h.2)

end LeanNCD
