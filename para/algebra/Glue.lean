/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import para.data_structure.HeterogeneousTaped

/-!
# The glue functor

The glue $\Gamma$ of *Models are Morphisms* (the paper, Definition
"Gluing", and the paper) sends a taped expression to one
expression of the target category. It sends a taped object $\boxtimes_i X_i$ to the
monoidal product $\prod_i F_i(X_i)$, a base morphism to the product $\prod_i F_i(f_i)$, and
a transfer to the morphism that moves the shared object from the position of the chain `s`
to the position of the chain `t`. the diagram library's counterpart is `para/algebra/tie_tapes.py`, which
gives the drop and the grab of each slot one wire of the hypergraph.

The glue needs three hypotheses. The target is braided. Each functor `F i` of a chain is
strong monoidal. The chains are listed once each, by a list `i :: l` with no repetition that
holds every chain. `chainProduct F i l` is the monoidal product of the chains in the order
of the list, nested to the right, and it is a strong monoidal functor under the first two
hypotheses. `glue` is `FreeTapedCategory.lift` of `chainProduct F i l`, so it is a functor,
and a strong monoidal one, by construction. The third hypothesis is used to send a transfer
through `chainProductChainIso`, which finds the object of a transfer at the position of its
chain.

- `glue` takes, for each permitted transfer, an isomorphism `share` between the images of
  the object it drops and the object it grabs. `glueHeterogeneous` and `glueTaped` take the
  equality of the images, and `glueTwoChains` is the case of two chains.
- `glue_map_transfer_slot` states that the glue of a transfer does not depend on its slot
  name, and the glue of every transfer is an isomorphism.

The compatibility of the glue with an inner broadcast is in
`para/algebra/GlueCoherence.lean`. The comparison between the glue of the inner broadcast
and the lift of the glue, `chainProductLiftIso`, is natural at a transfer for any braided
target, by `chainProduct_map_onChainMapIso_chain`. It is compatible with the products of the
two functors, by `chainProductLiftIso_μ`, when in addition the braiding of the target is
symmetric and every functor of a chain preserves the braiding.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- The monoidal product $F_i(X_i) \otimes (F_j(X_j) \otimes \cdots)$ of the chains, taken
in the order of the list `i :: l`. -/
def chainProduct [BraidedCategory D] (F : ∀ i, C i ⥤ D) : I → List I → ((∀ i, C i) ⥤ D)
  | i, [] => Pi.eval C i ⋙ F i
  | i, j :: l => (Pi.eval C i ⋙ F i).prod' (chainProduct F j l) ⋙ tensor D

section ChainProduct

variable [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- `chainProduct F i l` is strong monoidal. Its structure isomorphism interleaves the
factors of two products with the braiding of the target. -/
@[instance_reducible]
def chainProductMonoidal : ∀ (i : I) (l : List I), (chainProduct F i l).Monoidal
  | i, [] => inferInstanceAs (Pi.eval C i ⋙ F i).Monoidal
  | i, j :: l =>
      letI := chainProductMonoidal j l
      inferInstanceAs ((Pi.eval C i ⋙ F i).prod' (chainProduct F j l) ⋙ tensor D).Monoidal

instance (i : I) (l : List I) : (chainProduct F i l).Monoidal := chainProductMonoidal F i l

omit [DecidableEq I] [∀ i, MonoidalCategory (C i)] [∀ i, (F i).Monoidal] in
/-- The product of the chains `i :: j :: l` is $F_i(X_i)$ beside the product of `j :: l`. -/
theorem chainProduct_obj_cons (i j : I) (l : List I) (X : ∀ i, C i) :
    (chainProduct F i (j :: l)).obj X = (F i).obj (X i) ⊗ (chainProduct F j l).obj X := rfl

omit [DecidableEq I] [∀ i, MonoidalCategory (C i)] [∀ i, (F i).Monoidal] in
/-- The product of a family of morphisms over `i :: j :: l` is $F_i(f_i)$ beside the
product over `j :: l`. -/
theorem chainProduct_map_cons (i j : I) (l : List I) {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (chainProduct F i (j :: l)).map f = (F i).map (f i) ⊗ₘ (chainProduct F j l).map f := rfl

/-- A family that is the unit on every chain of the list is sent to the unit, through the
unit isomorphisms of the functors `F i`. -/
def chainProductUnitIso : ∀ (i : I) (l : List I) (s : I) (P : C s), s ∉ i :: l →
    ((chainProduct F i l).obj (onChain s P) ≅ 𝟙_ D)
  | i, [], _, P, hs =>
      (F i).mapIso (eqToIso (onChain_of_ne P (fun h => hs (h ▸ List.mem_singleton_self i)))) ≪≫
        (Functor.Monoidal.εIso (F i)).symm
  | i, j :: l, s, P, hs =>
      tensorIso
        ((F i).mapIso (eqToIso (onChain_of_ne P (fun h => hs (h ▸ List.mem_cons_self)))) ≪≫
          (Functor.Monoidal.εIso (F i)).symm)
        (chainProductUnitIso j l s P (fun h => hs (List.mem_cons_of_mem i h))) ≪≫
      λ_ (𝟙_ D)

/-- The family with `P` on the chain `s` and the unit elsewhere is sent to $F_s(P)$, when
`s` appears once in the list. -/
def chainProductChainIso : ∀ (i : I) (l : List I) (s : I) (P : C s), s ∈ i :: l →
    (i :: l).Nodup → ((chainProduct F i l).obj (onChain s P) ≅ (F s).obj P)
  | i, [], s, P, hs, _ => by
      obtain rfl := List.mem_singleton.mp hs
      exact (F s).mapIso (eqToIso (onChain_self s P))
  | i, j :: l, s, P, hs, hnd =>
      if h : s = i then by
        subst h
        exact tensorIso ((F s).mapIso (eqToIso (onChain_self s P)))
          (chainProductUnitIso F j l s P (List.nodup_cons.mp hnd).1) ≪≫ ρ_ ((F s).obj P)
      else
        tensorIso ((F i).mapIso (eqToIso (onChain_of_ne P (Ne.symm h))) ≪≫
            (Functor.Monoidal.εIso (F i)).symm)
          (chainProductChainIso j l s P ((List.mem_cons.mp hs).resolve_left h)
            (List.nodup_cons.mp hnd).2) ≪≫
        λ_ ((F s).obj P)

end ChainProduct

section Glue

variable [BraidedCategory D] {link : ∀ s t : I, C s → C t → Prop}
variable (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- The glue $\Gamma$ of a free taped category whose chains are listed, without
repetition, by `i :: l`. `share` identifies the object a transfer drops with the object it
grabs, in the target. The glue of the transfer of `P` on `s` to `Q` on `t` removes the units
of every other chain from $\Gamma(\boxtimes_i P_{[i = s]})$, applies `share`, and puts the
units back around the position of `t`. -/
def glue (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q)) :
    FreeTapedCategory C link ⥤ D :=
  FreeTapedCategory.lift (chainProduct F i l) (fun _ s t P Q h =>
    (chainProductChainIso F i l s P (hall s) hnd).hom ≫ (share s t P Q h).hom ≫
      (chainProductChainIso F i l t Q (hall t) hnd).inv)

variable (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
  (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))

/-- The glue is a strong monoidal functor. The paper's appendix "Monoidal Products of
Taped Expressions" states that gluing respects products when each $F_i$ is monoidal. -/
instance : (glue F i l hnd hall share).Monoidal := FreeTapedCategory.lift_monoidal _ _

/-- The glue of a taped object is the product of the images of its chains. -/
theorem glue_obj (X : FreeTapedCategory C link) :
    (glue F i l hnd hall share).obj X = (chainProduct F i l).obj X.chains := rfl

/-- The glue of a base morphism is the product of the images of its components. -/
theorem glue_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (glue F i l hnd hall share).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
      (chainProduct F i l).map f := rfl

/-- The glue of a transfer finds the dropped object at the position of `s`, applies
`share`, and places the grabbed object at the position of `t`. -/
theorem glue_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    (glue F i l hnd hall share).map (FreeTapedCategory.transfer α s t P Q h) =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ (share s t P Q h).hom ≫
        (chainProductChainIso F i l t Q (hall t) hnd).inv := rfl

/-- The glue of a transfer does not depend on its slot name. -/
theorem glue_map_transfer_slot (α β : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) :
    (glue F i l hnd hall share).map (FreeTapedCategory.transfer α s t P Q h) =
      (glue F i l hnd hall share).map (FreeTapedCategory.transfer β s t P Q h) := rfl

/-- The glue of a transfer is an isomorphism. -/
instance (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    IsIso ((glue F i l hnd hall share).map (FreeTapedCategory.transfer α s t P Q h)) := by
  rw [glue_map_transfer]
  exact ((chainProductChainIso F i l s P (hall s) hnd) ≪≫ (share s t P Q h) ≪≫
    (chainProductChainIso F i l t Q (hall t) hnd).symm).isIso_hom

end Glue

/-- The glue of the heterogeneous taped category, in which the shared object is the
equality $F_s(P_s) = F_t(P_t)$. -/
def glueHeterogeneous [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I)
    (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    HeterogeneousTaped F ⥤ D :=
  glue F i l hnd hall (fun _ _ _ _ h => eqToIso h)

instance [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I)
    (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    (glueHeterogeneous F i l hnd hall).Monoidal :=
  inferInstanceAs (glue F i l hnd hall _).Monoidal

/-- The glue $\Gamma : \boxtimes_{i \in I} \mathcal{C} \to \mathcal{C}$ of the taped category
over a braided category `C`. -/
def glueTaped {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    Taped I C ⥤ C :=
  glue (C := fun _ => C) (fun _ => 𝟭 C) i l hnd hall (fun _ _ _ _ h => eqToIso h.2)

instance {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    (glueTaped (C := C) i l hnd hall).Monoidal :=
  inferInstanceAs (glue (C := fun _ => C) (fun _ => 𝟭 C) i l hnd hall _).Monoidal

/-- The glue of a heterogeneous taped category over two chains, `0` and `1`, which the
paper uses for $(\mathbf{BS}, \mathrm{Id}) \boxtimes (\mathbf{BS}^{\mathrm{det}},
\hookrightarrow)$. -/
def glueTwoChains {C : Fin 2 → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] [BraidedCategory D] (F : ∀ i, C i ⥤ D)
    [∀ i, (F i).Monoidal] : HeterogeneousTaped F ⥤ D :=
  glueHeterogeneous F 0 [1] (by decide) (by decide)

/-- The glue over two chains sends a taped object to $F_0(X_0) \otimes F_1(X_1)$. -/
theorem glueTwoChains_obj {C : Fin 2 → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] [BraidedCategory D] (F : ∀ i, C i ⥤ D)
    [∀ i, (F i).Monoidal] (X : HeterogeneousTaped F) :
    (glueTwoChains F).obj X = (F 0).obj (X.chains 0) ⊗ (F 1).obj (X.chains 1) := rfl

/-- The glue over two chains sends a base morphism to $F_0(f_0) \otimes F_1(f_1)$. -/
theorem glueTwoChains_map_base {C : Fin 2 → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] [BraidedCategory D] (F : ∀ i, C i ⥤ D)
    [∀ i, (F i).Monoidal] {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (glueTwoChains F).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : HeterogeneousTaped F) ⟶ ⟨Y⟩) =
      (F 0).map (f 0) ⊗ₘ (F 1).map (f 1) := rfl

end LeanNCD
