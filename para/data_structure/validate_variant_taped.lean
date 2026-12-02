/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.VariantTaped

/-!
# Checks of the multidirectional heterogeneous taped category defined by variance

These checks exercise `para/data_structure/VariantTaped.lean`, in the manner of the diagram library's
`validate_*.py` files.
-/

set_option linter.hashCommand false

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant
  MultidirectionalCategory

#guard readBack covariant (1, 2) = (1, 2)
#guard readBack contravariant (1, 2) = (2, 1)
#guard ThreePhase.variance .reverse = contravariant
#guard decide (ThreePhase.forward ≤ ThreePhase.reverse)
#guard decide (ThreePhase.reverse ≤ ThreePhase.update)
#guard !decide (ThreePhase.update ≤ ThreePhase.forward)

variable {C : Type} [Category C] [MonoidalCategory C]

example : (VariantTapedData.twoChain C).functor .reverse = unopUnop C := rfl

example (P : C) : (VariantTapedData.twoChain C).image .reverse (op P) = P := rfl

example (P : C) :
    (VariantTapedData.twoChain C).transferSource .forward .reverse P (op P) = pair P P := rfl

example (P : C) :
    (VariantTapedData.twoChain C).transferTarget .forward .reverse P (op P) =
      pair (𝟙_ C) (𝟙_ C) := rfl

example (α : UID) (P : C) :
    (VariantTaped.twoChainEquivalence C).functor.map (VariantTaped.twoChainTransfer α P) =
      MultidirectionalCategory.transfer α P :=
  VariantTaped.twoChainEquivalence_transfer α P

example (P : C) (Q : Cᵒᵖ) :
    (VariantTapedData.twoChain C).dropType .forward P = (P, 𝟙_ C) ∧
      (VariantTapedData.twoChain C).grabType .reverse Q = (Q, 𝟙_ Cᵒᵖ) :=
  ⟨rfl, rfl⟩

example (P : Cᵒᵖ) (Q : C) :
    (VariantTapedData.threePhase C).transferSource .reverse .update P Q = (fun _ => 𝟙_ _) ∧
      (VariantTapedData.threePhase C).transferTarget .reverse .update P Q =
        Function.update (Function.update (fun _ => 𝟙_ _) .reverse P) .update Q :=
  VariantTapedData.transfer_contravariant_covariant (V := VariantTapedData.threePhase C)
    (s := .reverse) (t := .update) rfl rfl P Q

example : Schedulable (VariantTapedData.threePhase C).variance ThreePhase.trainingStep :=
  ThreePhase.trainingStep_schedulable C

example (P : C) :
    ¬ (VariantTapedData.twoChain C).link .reverse .forward (op P) P :=
  fun h => TwoChain.not_reverse_le_forward h.2.1

example (P : C) :
    (VariantTapedData.taped Bool C).link true false P P ∧
      (VariantTapedData.taped Bool C).link false true P P :=
  ⟨⟨by decide, trivial, rfl⟩, ⟨by decide, trivial, rfl⟩⟩

example {I : Type} {K : I → Type} [∀ i, Category (K i)] [∀ i, MonoidalCategory (K i)]
    (V : VariantTapedData I K C) {s t : I} (hst : ¬ V.Precedes s t) (P : K s) (Q : K t) :
    ¬ V.link s t P Q :=
  fun h => hst h.2.1

example : (VariantTapedData.ofMultidirectionalData (MultidirectionalData.twoChain C)
    (MultidirectionalData.twoChain_ordered C)).Agrees (MultidirectionalData.twoChain C) :=
  VariantTapedData.ofMultidirectionalData_agrees _ _

example :
    VariantTaped (VariantTapedData.taped Bool C) ⥤ HeterogeneousTaped (fun _ : Bool => 𝟭 C) :=
  VariantTaped.toHeterogeneous _

example : Taped Bool C ⥤ VariantTaped (VariantTapedData.taped Bool C) := Taped.toVariant Bool C

end LeanNCD
