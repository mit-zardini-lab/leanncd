/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.TapedRearrangement

namespace LeanNCD

open CategoryTheory MonoidalCategory

#guard List.ofFn (adjSwap 2 0) = [1, 0, 2]
#guard List.ofFn (adjSwap 3 2) = [0, 1, 3, 2]
#guard List.ofFn (adjSwap 4 1) = [0, 2, 1, 3, 4]
#guard (List.finRange 4).all fun i => List.ofFn (adjSwap 4 i) =
  List.ofFn ⇑(Equiv.swap i.castSucc i.succ)

example : ChainProductBraidedConjecture := chainProductBraided

example {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (d : CovariantOrContravariant) :
    (Directed.symmetricCategory (C := C) d).toBraidedCategory = Directed.braidedCategory d :=
  rfl

example {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (BraidedMultidirectionalTaped (MultidirectionalData.twoChain C)) :=
  inferInstance

example {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (BraidedVariantTaped (VariantTapedData.twoChain C)) :=
  inferInstance

example {C : Type} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
    (A B : Fin 3 → FreeTapedCategory.BraidedTaped (fun _ : Bool => C) (tapedLink Bool C))
    (f : ∀ k, A k ⟶ B k) :
    finTensorMap f ≫ cartesianChainsBraidedTapedRearrangement.map (adjSwap 2 1)
        (by rw [adjSwap_eq_swap]; exact Equiv.bijective _) B =
      cartesianChainsBraidedTapedRearrangement.map (adjSwap 2 1)
        (by rw [adjSwap_eq_swap]; exact Equiv.bijective _) A ≫
        finTensorMap (fun j => f (adjSwap 2 1 j)) :=
  cartesianChainsBraidedTapedRearrangement_natural _ _ f

end LeanNCD
