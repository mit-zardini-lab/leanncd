/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Probability.Kernel.Category.Stoch
import para.algebra.TapedMarkov

/-!
# Checks of the braided, symmetric and Markov heterogeneous taped categories

Each `example` states a property of `para/algebra/TapedSymmetric.lean` or
`para/algebra/TapedMarkov.lean`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory FreeTapedCategory

section Levels

variable {I : Type} [DecidableEq I] {C : I → Type} [∀ i, Category.{0} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}

example [∀ i, BraidedCategory (C i)] : BraidedCategory (BraidedTaped C link) := inferInstance

example [∀ i, SymmetricCategory (C i)] : SymmetricCategory (BraidedTaped C link) :=
  inferInstance

example [∀ i, BraidedCategory (C i)] : (baseQuotient (braidingRearrangement C link)).Braided :=
  inferInstance

example [∀ i, MarkovCategory (C i)] : MarkovCategory (MarkovTaped C link) := inferInstance

example [∀ i, BraidedCategory (C i)] {X Y : BraidedTaped C link} (f : X ⟶ Y)
    (Z : BraidedTaped C link) : f ▷ Z ≫ (β_ Y Z).hom = (β_ X Z).hom ≫ Z ◁ f :=
  BraidedCategory.braiding_naturality_left f Z

example [∀ i, BraidedCategory (C i)] (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) (Z : BraidedTaped C link) :
    (MonoidalQuotient.mk (transfer α s t P Q h) ▷ Z) ≫ (β_ _ Z).hom =
      (β_ _ Z).hom ≫ (Z ◁ MonoidalQuotient.mk (transfer α s t P Q h)) :=
  BraidedCategory.braiding_naturality_left _ Z

example [∀ i, MarkovCategory (C i)] (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) :
    MonoidalQuotient.mk (r := NaturalAt IsTransfer (markovRearrangement C link))
        (transfer α s t P Q h) ≫ discardQ _ = discardQ _ :=
  discard_natural _

example [∀ i, CopyDiscardCategory (C i)] {D : Type} [Category.{0} D] [MonoidalCategory D]
    [MarkovCategory D] (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (hdel : ∀ X : ∀ i, C i, G.map (fun _ => ComonObj.counit : X ⟶ 𝟙_ (∀ i, C i)) =
      ComonObj.counit ≫ Functor.LaxMonoidal.ε G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) :
    (liftMarkov G hB hdel τ).map (MonoidalQuotient.mk (transfer α s t P Q h)) = τ α s t P Q h :=
  rfl

end Levels

example {I : Type} {C : I → Type} [∀ i, Category.{0} (C i)] [∀ i, MonoidalCategory (C i)]
    [∀ i, BraidedCategory (C i)] {Transfer : (∀ i, C i) → (∀ i, C i) → Type} {D : Type}
    [Category.{0} D] [MonoidalCategory D] [BraidedCategory D] (G : (∀ i, C i) ⥤ D)
    [G.Monoidal] (hB : PreservesBraiding G)
    (τ : ∀ {X Y : ∀ i, C i}, Transfer X Y → (G.obj X ⟶ G.obj Y)) {X Y : ∀ i, C i}
    (t : Transfer X Y) :
    (FreeDirectedTapedCategory.liftBraidedDirected G hB τ).map
      (MonoidalQuotient.mk (FreeDirectedTapedCategory.transfer t)) = τ t :=
  rfl

example {I : Type} {C : I → Type} [∀ i, Category.{0} (C i)] [∀ i, MonoidalCategory (C i)]
    [∀ i, SymmetricCategory (C i)] {Transfer : (∀ i, C i) → (∀ i, C i) → Type} :
    SymmetricCategory (FreeDirectedTapedCategory.BraidedDirectedTaped C Transfer) :=
  inferInstance

noncomputable example : MarkovCategory (MarkovTaped (fun _ : Fin 3 => Stoch.{0})
    (fun _ _ P Q => P = Q)) := inferInstance

example : SymmetricCategory (BraidedTaped (fun _ : Bool => Width) (tapedLink Bool Width)) :=
  inferInstance

#guard width (fun _ => oneWire) = 1

#guard width everyChainOneWire.chains + width everyChainOneWire.chains = 2

example (α : UID) :
    (Taped.transfer (C := Width) α Bool.false_ne_true oneWire ▷ everyChainOneWire) ≫
        chainBraiding _ everyChainOneWire ≠
      chainBraiding _ everyChainOneWire ≫
        (everyChainOneWire ◁ Taped.transfer (C := Width) α Bool.false_ne_true oneWire) :=
  taped_transfer_not_braidingNatural α

#guard (separating.map
    ((Taped.transfer (C := Width) ⟨0⟩ Bool.false_ne_true oneWire ▷ everyChainOneWire) ≫
      chainBraiding _ everyChainOneWire)) (fun _ => false) ⟨0, by decide⟩ = true

#guard (separating.map (chainBraiding _ everyChainOneWire ≫
    (everyChainOneWire ◁ Taped.transfer (C := Width) ⟨0⟩ Bool.false_ne_true oneWire)))
    (fun _ => false) ⟨0, by decide⟩ = false

end LeanNCD
