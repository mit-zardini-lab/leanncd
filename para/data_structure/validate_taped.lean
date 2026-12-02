/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Probability.Kernel.Category.Stoch
import para.algebra.Glue
import para.registries.StandardLevels

/-!
# Checks of the taped categories, the glue and the standard levels

Each `example` states a property of `para/data_structure/Taped.lean`,
`para/data_structure/HeterogeneousTaped.lean`, `para/algebra/Glue.lean` or
`para/registries/StandardLevels.lean` that the paper relies on.
-/

set_option linter.hashCommand false

namespace LeanNCD

open CategoryTheory MonoidalCategory

section Taped

variable {C : Type} [Category C] [MonoidalCategory C]

example : MonoidalCategory (Taped (Fin 3) C) := inferInstance

example (X Y : Fin 3 → C) (f : X ⟶ Y) :
    (FreeTapedCategory.base.map f : (⟨X⟩ : Taped (Fin 3) C) ⟶ ⟨Y⟩) ≫ 𝟙 _ =
      FreeTapedCategory.base.map f := Category.comp_id _

example (X Y Z : Fin 3 → C) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (FreeTapedCategory.base.map (f ≫ g) : (⟨X⟩ : Taped (Fin 3) C) ⟶ ⟨Z⟩) =
      FreeTapedCategory.base.map f ≫ FreeTapedCategory.base.map g :=
  Functor.map_comp _ _ _

example [BraidedCategory C] (X Y : Fin 3 → C) (f : X ⟶ Y) (α : UID) (P : C) :
    (FreeTapedCategory.baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f ▷ ⟨onChain (C := fun _ => C) 2 P⟩) ≫
        FreeTapedCategory.transferOver (link := tapedLink (Fin 3) C) Y α 2 0 P P
          ⟨by decide, rfl⟩ =
      FreeTapedCategory.transferOver X α 2 0 P P ⟨by decide, rfl⟩ ≫
        (⟨onChain (C := fun _ => C) 0 P⟩ ◁ FreeTapedCategory.baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f) :=
  FreeTapedCategory.transfer_sliding f α 2 0 P P _

example [BraidedCategory C] : (glueTaped (I := Fin 3) (C := C) 0 [1, 2] (by decide)
    (by decide)).Monoidal := inferInstance

example [BraidedCategory C] (X : Taped (Fin 3) C) :
    (glueTaped (C := C) 0 [1, 2] (by decide) (by decide)).obj X =
      X.chains 0 ⊗ (X.chains 1 ⊗ X.chains 2) := rfl

example [BraidedCategory C] (α : UID) (P : C) :
    IsIso ((glueTaped (C := C) 0 [1, 2] (by decide) (by decide)).map
      (Taped.transfer α (show (1 : Fin 3) ≠ 0 by decide) P)) := by
  unfold glueTaped Taped.transfer
  infer_instance

end Taped

section StandardLevels

#guard [Level.parameters, Level.seeds, Level.main].length = 3
#guard decide ([Level.parameters, Level.seeds, Level.main].Nodup)

noncomputable example {Det : Type 1} [Category.{0} Det] [MonoidalCategory Det] (ι : Det ⥤ Stoch.{0})
    [ι.Monoidal] : (glueStandardLevels ι).Monoidal := inferInstance

noncomputable example : Category (DeterministicSubcategory Stoch.{0}) := inferInstance

end StandardLevels

end LeanNCD
