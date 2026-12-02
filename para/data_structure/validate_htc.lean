/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.data_structure.HTC

/-!
# Checks of the heterogeneous taped category

The heterogeneous taped category over two chains of `Width`, with identity functors into
`Width`, is symmetric monoidal. Its glue exists. A transfer commutes with the braiding in it
and does not commute with the chainwise braiding in the free construction.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

example : HTCData (fun _ : Bool => 𝟭 Width) := identityHTCData Bool Width

example : SymmetricCategory (HTC (fun _ : Bool => 𝟭 Width) (identityHTCData Bool Width)) :=
  inferInstance

example : SymmetricCategory (TapedHTC Bool Width) := inferInstance

example : TapedHTC Bool Width ⥤ Width :=
  HTC.glue _ (identityHTCData Bool Width) false [true] (by decide) (by decide)

example : HTC.quotient _ (identityHTCData Bool Width) ⋙
      HTC.glue _ (identityHTCData Bool Width) false [true] (by decide) (by decide) =
    glueHeterogeneous (fun _ : Bool => 𝟭 Width) false [true] (by decide) (by decide) :=
  HTC.glue_spec _ _ _ _ _ _

example (α : UID) (Z : TapedHTC Bool Width) :
    (HTC.transfer _ (identityHTCData Bool Width) α (s := false) (t := true) oneWire oneWire rfl
        ▷ Z) ≫ (β_ _ Z).hom =
      (β_ _ Z).hom ≫
        (Z ◁ HTC.transfer _ (identityHTCData Bool Width) α (s := false) (t := true) oneWire
          oneWire rfl) :=
  HTC.transfer_braiding (fun _ : Bool => 𝟭 Width) _ α oneWire oneWire rfl Z

example (α : UID) :
    (HeterogeneousTaped.transfer (fun _ : Bool => 𝟭 Width) α (s := false) (t := true) oneWire
        oneWire rfl ▷ everyChainOneWireHeterogeneous) ≫
        FreeTapedCategory.chainBraiding _ everyChainOneWireHeterogeneous ≠
      FreeTapedCategory.chainBraiding _ everyChainOneWireHeterogeneous ≫
        (everyChainOneWireHeterogeneous ◁ HeterogeneousTaped.transfer
          (fun _ : Bool => 𝟭 Width) α (s := false) (t := true) oneWire oneWire rfl) :=
  free_heterogeneous_not_braided α

example (α : UID) :
    ¬ ∀ (A B Z : Taped Bool Width) (f : A ⟶ B),
      (f ▷ Z) ≫ FreeTapedCategory.chainBraiding B Z =
        FreeTapedCategory.chainBraiding A Z ≫ (Z ◁ f) :=
  free_taped_not_braided α

example : FreeTapedCategory.BraidedTaped (fun _ : Bool => Width) (tapedLink Bool Width) ⥤
    TapedHTC Bool Width :=
  TapedHTC.ofTaped Bool Width

example {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C]
    (h : (VariantTapedData.twoChain C).FunctorsPreserveBraiding) :
    SymmetricCategory (MDHTC (VariantTapedData.twoChain C) h) :=
  inferInstance

example {M : Type} [Category.{0} M] [MonoidalCategory M] [MarkovCategory M]
    {Det : Type} [Category.{0} Det] [MonoidalCategory Det] [SymmetricCategory Det]
    (ι : Det ⥤ M) [ι.Monoidal] (hι : PreservesBraiding ι) :
    SymmetricCategory (StandardLevelsHTC ι hι) :=
  inferInstance

#guard (Level.parameters :: [Level.seeds, Level.main]).length = 3

end LeanNCD
