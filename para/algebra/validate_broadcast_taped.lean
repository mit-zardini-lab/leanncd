/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.OuterBroadcast

/-!
# Checks of the inner and outer broadcasts

Each `example` states a property of `para/algebra/BroadcastTaped.lean`,
`para/algebra/OuterBroadcast.lean` or `para/registries/ObjectLift.lean` that
the paper relies on. The second half states the pieces of the
linear layer followed by dropout of Figure "broadcast-linear-dropout", with abstract
objects and morphisms: a weight `W` grabbed from the parameters, a Bernoulli seed `bern`
sampled on the seeds chain and transferred to the main chain, and the deterministic
functions `linear` and `dropout` on the main chain.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

#guard Level.slotKind .parameters = SlotKind.outer
#guard Level.slotKind .seeds = SlotKind.inner
#guard Level.slotKind .main = SlotKind.inner

section InnerBroadcast

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

example (n : Nat) : (innerBroadcastTaped (I := Fin 3) C n).Monoidal := inferInstance

example (n : Nat) (X : Taped (Fin 3) C) :
    ((innerBroadcastTaped C n).obj X).chains 1 = (liftFunctor C n).obj (X.chains 1) := rfl

example (n : Nat) (α : UID) (P : C) :
    (innerBroadcastTaped (I := Fin 3) C n).map
        (Taped.transfer α (show (2 : Fin 3) ≠ 0 by decide) P) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun _ => liftFunctor C n) 2 P).hom ≫
        Taped.transfer α (show (2 : Fin 3) ≠ 0 by decide) ((liftFunctor C n).obj P) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun _ => liftFunctor C n) 0 P).inv := rfl

example (S : Type) [Category S] [MonoidalCategory S] [SymmetricCategory S] (n : Nat) :
    innerBroadcastTaped S n ⋙ glueTaped (I := Fin 3) 0 [1, 2] (by decide) (by decide) ≅
      glueTaped 0 [1, 2] (by decide) (by decide) ⋙ liftFunctor S n :=
  glueTapedInnerBroadcastIso n 0 [1, 2] (by decide) (by decide)

example (S : Type) [Category S] [MonoidalCategory S] [SymmetricCategory S] (n : Nat) :
    PreservesBraiding (liftFunctor S n) :=
  liftFunctor_preservesBraiding (BraidingSymmetric.of_symmetric S) n

example (C : Type) [Category C] [MonoidalCategory C] (n : Nat) :
    LiftCommutes (fun _ : Fin 2 => 𝟭 C) n := LiftCommutes.id n

end InnerBroadcast

section LinearDropout

variable {M : Type} [Category M] [MonoidalCategory M] [BraidedCategory M]
variable {Det : Type} [Category Det] [CartesianMonoidalCategory Det] [BraidedCategory Det]
variable {ι : Det ⥤ M} {n : Nat} (hι : InclusionLiftCommutes ι n)

/-- The grab of the weight `W` by the main chain, the slot `α` of the figure. -/
abbrev grabWeight (α : UID) (W : levelChains M Det .parameters) :
    (⟨onChain .parameters W⟩ : GrabbedStandardLevels ι) ⟶ ⟨onChain .main W⟩ :=
  FreeTapedCategory.transfer α Level.parameters Level.main W W ⟨rfl, by decide⟩

/-- The transfer of the Bernoulli sample to the main chain, the slot `β` of the figure,
which needs the object `two` of the main chain to be sent to the sample space. -/
abbrev transferSeed (β : UID) (two : levelChains M Det .main)
    (two_M : levelChains M Det .seeds) (h : ι.obj two = two_M) :
    (⟨onChain .seeds two_M⟩ : GrabbedStandardLevels ι) ⟶ ⟨onChain .main two⟩ :=
  FreeTapedCategory.transfer β Level.seeds Level.main two_M two ⟨h.symm, by decide⟩

example (α : UID) (W : levelChains M Det .parameters) :
    (outerBroadcast hι).map (grabWeight α W) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters W).hom ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (onChainHom (C := levelChains M Det) .parameters (copyLift (Det := Det) W n)) ≫
        FreeTapedCategory.transfer α Level.parameters Level.main ((liftFunctor Det n).obj W)
          ((levelLift n Level.main).obj W) (parameterGrabLink_copy hι .main W W ⟨rfl, by decide⟩) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .main W).inv :=
  outerBroadcast_map_grab hι α W W _

example [ι.Monoidal] (α : UID) (W : levelChains M Det .parameters) :
    (glueGrabbed ι).map ((outerBroadcast hι).map (grabWeight α W)) =
      (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters W).hom ≫
        (chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .parameters W
          (Level.mem_standardOrder _) Level.standardOrder_nodup).hom ≫
        ι.map (copyLift (Det := Det) W n) ≫
        eqToHom (parameterGrabLink_copy hι .main W W ⟨rfl, by decide⟩).1 ≫
        (chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .main
          ((levelLift n .main).obj W) (Level.mem_standardOrder _)
          Level.standardOrder_nodup).inv ≫
        (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .main W).inv :=
  glue_outerBroadcast_grab hι α W W _

example (β : UID) (two : levelChains M Det .main) (two_M : levelChains M Det .seeds)
    (h : ι.obj two = two_M) :
    (outerBroadcast hι).map (transferSeed β two two_M h) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .seeds two_M).hom ≫
        FreeTapedCategory.transfer β Level.seeds Level.main ((levelLift n Level.seeds).obj two_M)
          ((levelLift n Level.main).obj two)
          (parameterGrabLink_lift hι Level.seeds Level.main (by decide) two_M two
            ⟨h.symm, by decide⟩) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .main two).inv :=
  outerBroadcast_map_seed hι β two_M two _

example (two_M : M) (bern : 𝟙_ M ⟶ two_M) :
    ((outerBroadcast hι).map (FreeTapedCategory.base.map
        (onChainHom (C := levelChains M Det) .seeds bern) :
          (⟨onChain .seeds (𝟙_ M)⟩ : GrabbedStandardLevels ι) ⟶ ⟨onChain .seeds two_M⟩)) =
      FreeTapedCategory.base.map (fun l => (levelLift n l).map
        (onChainHom (C := levelChains M Det) .seeds bern l)) :=
  outerBroadcast_map_base hι _

example (X Y W : Det) (linear : W ⊗ X ⟶ Y) :
    (levelLift (M := M) n .main).map linear = lift n linear := rfl

example (W : Det) : (levelLift (M := M) (Det := Det) n .parameters).obj W = W := rfl

example {W W' : Det} (update : W ⟶ W') :
    update ≫ copyLift W' n = copyLift W n ≫ lift n update := copyLift_natural update n

end LinearDropout

end LeanNCD
