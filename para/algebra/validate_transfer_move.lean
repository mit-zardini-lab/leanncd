/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.VariantTransferMove
import graphs.processing.TransferMoveGraph
import para.algebra.TransferMoveOptic
import para.algebra.TransferMoveHTC
import para.algebra.TransferMoveMultiGrab

/-!
# Checks of the transfer move

The first section checks the move on the chains `false` and `true` of `Type`: one move
relates two morphisms with the same glue and different cuts. The second checks the
normal form and the fragment of completeness for identity functors. The third checks the
move on the two-chain category and in the all-covariant category. The fourth computes the
unified graph and the cuts of the hypergraph model on concrete UIDs. The fifth checks the
closure of the move on the two-chain category and its soundness for $\Phi$ over `Type`, and
the round trip, which glues to the identity.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory FreeTapedCategory

section CutsDiffer

variable (α : UID)

example : GlueCongruent (glueHeterogeneous (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)
    false [true] (by decide) (by decide)) (moveSource α) (moveTarget α) :=
  transferMove_example_glueCongruent α

example : moveSource α ≠ moveTarget α := transferMove_ne α

example : ¬ TransferMoveCongruence (fun _ : Bool => 𝟭 Type)
    (roundTrip (C := fun _ : Bool => Type) (link := heterogeneousLink (fun _ => 𝟭 Type))
      α α false true Bool Bool rfl rfl) (𝟙 _) :=
  roundTrip_not_transferMoveCongruence (C := fun _ : Bool => Type)
    (link := heterogeneousLink (fun _ => 𝟭 Type)) (fun _ => 𝟭 Type) α α false true Bool Bool
    rfl rfl

example : GlueCongruent (glueHeterogeneous (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)
    false [true] (by decide) (by decide))
    (roundTrip (C := fun _ : Bool => Type) (link := heterogeneousLink (fun _ => 𝟭 Type))
      α α false true Bool Bool rfl rfl) (𝟙 _) :=
  roundTrip_glueCongruent (C := fun _ : Bool => Type)
    (link := heterogeneousLink (fun _ => 𝟭 Type)) (fun _ => 𝟭 Type) false [true] (by decide)
    (by decide) (fun _ _ _ _ h => eqToIso h) (fun _ _ _ _ h => ⟨h, rfl⟩) α α false true Bool Bool
    rfl rfl

example : (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type))
      false).map (moveSourceNot α) ≠
    (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
      (moveTargetNot α) :=
  transferMove_cut_ne_sameObject α

example : GlueCongruent (glueHeterogeneous (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)
    false [true] (by decide) (by decide)) (moveSourceNot α) (moveTargetNot α) :=
  TransferMoveCongruence.glueCongruent_heterogeneous _ _ _ _ _
    (TapedCongruence.of (transferMove_example_not α))

example {E : Type} [Category E] [MonoidalCategory E] [SymmetricCategory E]
    {X Y : Taped Bool E} (f g : X ⟶ Y)
    (h : TapedCongruence (GlueGenerator (C := fun _ : Bool => E) (fun _ => 𝟭 E)) f g) :
    GlueCongruent (glueTaped false [true] (by decide) (by decide)) f g :=
  transferMoveComplete_sound false [true] _ _ f g h

example {E : Type} [Category E] [MonoidalCategory E] [BraidedCategory E] :
    GlueGeneratorSplitSound (C := fun _ : Bool => E) (link := tapedLink Bool E) (fun _ => 𝟭 E)
      false [true] (by decide) (by decide) (fun _ _ _ _ h => eqToIso h.2) :=
  glueGeneratorSplitSound_taped _ _ _ _

example {E : Type} [Category E] [MonoidalCategory E] [BraidedCategory E] :
    GlueGeneratorUnitSound (C := fun _ : Bool => E) (link := tapedLink Bool E) (fun _ => 𝟭 E)
      false [true] (by decide) (by decide) (fun _ _ _ _ h => eqToIso h.2) :=
  glueGeneratorUnitSound_taped _ _ _ _

end CutsDiffer

section Fragment

variable {E : Type} [Category E] [MonoidalCategory E] [BraidedCategory E] (α : UID)
variable {P P₁ P₂ Q : E} (g₁ : P ⟶ P₁) (k₁ : P₁ ⟶ Q) (g₂ : P ⟶ P₂) (k₂ : P₂ ⟶ Q)

example :
    GlueCongruent (glueHeterogeneous (C := fun _ : Bool => E) (fun _ => 𝟭 E) false [true]
        (by decide) (by decide))
        (onChainBase (C := fun _ : Bool => E) false g₁ ≫
          HeterogeneousTaped.transfer (C := fun _ : Bool => E) (fun _ => 𝟭 E) α
            (s := false) (t := true) P₁ P₁ rfl ≫ onChainBase (C := fun _ : Bool => E) true k₁)
        (onChainBase (C := fun _ : Bool => E) false g₂ ≫
          HeterogeneousTaped.transfer (C := fun _ : Bool => E) (fun _ => 𝟭 E) α
            (s := false) (t := true) P₂ P₂ rfl ≫ onChainBase (C := fun _ : Bool => E) true k₂) ↔
      TransferMoveCongruence (fun _ : Bool => 𝟭 E)
        (onChainBase (C := fun _ : Bool => E) false g₁ ≫
          HeterogeneousTaped.transfer (C := fun _ : Bool => E) (fun _ => 𝟭 E) α
            (s := false) (t := true) P₁ P₁ rfl ≫ onChainBase (C := fun _ : Bool => E) true k₁)
        (onChainBase (C := fun _ : Bool => E) false g₂ ≫
          HeterogeneousTaped.transfer (C := fun _ : Bool => E) (fun _ => 𝟭 E) α
            (s := false) (t := true) P₂ P₂ rfl ≫ onChainBase (C := fun _ : Bool => E) true k₂) :=
  glueCongruent_iff_transferMoveCongruence_id false [true] (by decide) (by decide) α false true
    g₁ k₁ g₂ k₂

end Fragment

section Variant

variable {E : Type} [Category E] [MonoidalCategory E] (α : UID) {P P' : E} (h : P ⟶ P')

example : VariantTransferMove (VariantTapedData.twoChain E)
    (FreeDirectedTapedCategory.baseHom (X := ⟨MultidirectionalCategory.pair P P'⟩)
        (Y := ⟨MultidirectionalCategory.pair P' P'⟩) (MultidirectionalCategory.pairHom h (𝟙 P')) ≫
      VariantTaped.twoChainTransfer α P')
    (FreeDirectedTapedCategory.baseHom (X := ⟨MultidirectionalCategory.pair P P'⟩)
        (Y := ⟨MultidirectionalCategory.pair P P⟩) (MultidirectionalCategory.pairHom (𝟙 P) h) ≫
      VariantTaped.twoChainTransfer α P) :=
  VariantTransferMove.twoChain α h

example [BraidedCategory E] {X Y : VariantTaped (VariantTransferMove.covariantData
      (indiscretePreorder Bool) (fun _ : Bool => 𝟭 E))} {f g : X ⟶ Y}
    (hfg : VariantTransferMove _ f g) :
    GlueCongruent (VariantTransferMove.toHeterogeneousCovariant _ _ ⋙
      glueHeterogeneous (C := fun _ : Bool => E) (fun _ => 𝟭 E) false [true] (by decide)
        (by decide)) f g :=
  VariantTransferMove.glueCongruent_covariant _ _ _ _ _ _ hfg

end Variant

section Graph

open TapedExpr

#guard (moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).unified =
  [⟨⟨0⟩, 7, [⟨1⟩], [⟨2⟩]⟩]

#guard (moveAfter (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).unified =
  [⟨⟨0⟩, 7, [⟨1⟩], [⟨3⟩]⟩]

#guard ((moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).cut false).length = 2

#guard ((moveAfter (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).cut false).length = 1

example : (moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).cut true ≠
    (moveAfter (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩).cut true :=
  cut_moveBefore_ne_target (by decide) _ _ _ _ _ _ _ _

#guard (([.base false ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩] ++ moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ ++
    [.base true ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]) : TapedExpr ℕ Bool).unified =
  [⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩, ⟨⟨0⟩, 7, [⟨1⟩], [⟨2⟩]⟩, ⟨⟨11⟩, 6, [⟨2⟩], [⟨5⟩]⟩]

#guard (([.base false ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩] ++ moveAfter (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ ++
    [.base true ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]) : TapedExpr ℕ Bool).unified =
  [⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩, ⟨⟨0⟩, 7, [⟨1⟩], [⟨3⟩]⟩, ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]

example : RenamingEquiv
    (([.base false ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩] ++ moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ ++
      [.base true ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]) : TapedExpr ℕ Bool).unified
    (([.base false ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩] ++ moveAfter (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ ++
      [.base true ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]) : TapedExpr ℕ Bool).unified :=
  unified_move_renamingEquiv _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

example : (([.base false ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩] ++ moveBefore (M := ℕ) false true ⟨0⟩ 7 ⟨1⟩ ⟨2⟩ ⟨3⟩ ⟨4⟩ ++
    [.base true ⟨⟨11⟩, 6, [⟨3⟩], [⟨5⟩]⟩]) : TapedExpr ℕ Bool).cut false =
  [.base ⟨⟨10⟩, 5, [⟨0⟩], [⟨1⟩]⟩, .base ⟨⟨0⟩, 7, [⟨1⟩], [⟨2⟩]⟩, .drop ⟨4⟩ ⟨2⟩] :=
  rfl

end Graph

section Closure

open MultidirectionalCategory

example (α β : UID) (h : (Bool : Type) ⟶ Unit) :
    GlueCongruent toOptic (base h (𝟙 (Unit : Type)) ≫ transfer α (Unit : Type))
      (base (𝟙 (Bool : Type)) h ≫ transfer β (Bool : Type)) :=
  (TwoChainMoveCongruence.sliding α β h).glueCongruent

example (α α' : UID) (m : (Bool : Type) ⟶ Unit) :
    TwoChainMoveCongruence Type
      (base ((Bool : Type) ◁ m) (𝟙 ((Bool : Type) ⊗ (Unit : Type))) ≫
        whiskeredTransfer α (Bool : Type) (Bool : Type) (Unit : Type))
      (base (𝟙 ((Bool : Type) ⊗ (Bool : Type))) ((Bool : Type) ◁ m) ≫
        whiskeredTransfer α' (Bool : Type) (Bool : Type) (Bool : Type)) :=
  TwoChainMoveCongruence.whiskered α α' m

example {X Y : VariantTaped (VariantTapedData.twoChain Type)} {f g : X ⟶ Y}
    (h : VariantTransferMove (VariantTapedData.twoChain Type) f g) :
    GlueCongruent ((VariantTaped.twoChainEquivalence Type).functor ⋙ toOptic) f g :=
  VariantTransferMove.twoChain_glueCongruent h

example (α β : UID) :
    GlueCongruent (glueTaped (C := Type) false [true] (by decide) (by decide))
      (FreeTapedCategory.transfer (link := tapedLink Bool Type) α false true (ℕ : Type) ℕ
          ⟨by decide, rfl⟩ ≫
        FreeTapedCategory.transfer (link := tapedLink Bool Type) β true false (ℕ : Type) ℕ
          ⟨by decide, rfl⟩)
      (𝟙 _) :=
  roundTrip_glueCongruent (C := fun _ : Bool => Type) (fun _ => 𝟭 Type) false [true]
    (by decide) (by decide) _ (fun _ _ _ _ h => ⟨h.2, rfl⟩) α β false true ℕ ℕ _ _

end Closure

end LeanNCD
