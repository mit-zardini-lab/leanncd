/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.SymmetricAction

/-!
# The bijection and injection levels of the rearrangements in a symmetric monoidal category

`para/algebra/FinRearrangement.lean` states two Props that this file proves.
`symmetricHasBijectionRearrangements` proves `SymmetricHasBijectionRearrangements`: every
symmetric monoidal category has a rearrangement structure for the bijections of Fin whose image
of the swap is the braiding. `naturalDeletionHasInjectionRearrangements` proves
`NaturalDeletionHasInjectionRearrangements`: every symmetric monoidal category with a deletion
natural in every morphism has a rearrangement structure for the injections whose image of
`! : 0 → 1` is the deletion.

The structures are `symmetricBijectionRearrangement`, built from `permuteTensor` of
`algebra/SymmetricAction.lean`, and `deletionInjectionRearrangement`, built from
`injectTensor`. The rearrangement of a map $\varphi$ moves the input $\varphi(0)$ to the front
with braidings and recurses. A `RearrangementStructure` asks for no compatibility with the
monoidal product across arities, and this file proves none for the two structures.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

/-- A Fin map admitted at the bijection level is a bijection. -/
theorem bijective_of_admits {m n : ℕ} {φ : Fin m → Fin n} (h : FinMapLevel.bijections.admits φ) :
    Function.Bijective φ := h

variable (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The rearrangement structure of a symmetric monoidal category for the bijections of Fin,
WWM's $[\varphi]_A$ for a bijection $\varphi$. -/
noncomputable def symmetricBijectionRearrangement : RearrangementStructure .bijections D where
  map φ hφ A :=
    permuteTensor (Equiv.ofBijective φ (bijective_of_admits hφ)) (fun j => 𝟙 (A (φ j)))
  map_id A := by
    refine (permuteTensor_congr (Equiv.ofBijective _ _) (Equiv.refl _) (fun _ => rfl) _).trans
      ((permuteTensor_refl (A := A) (B := A) _).trans ?_)
    simp only [Equiv.refl_apply, Equiv.ofBijective_apply, id_eq, Category.comp_id]
    exact finTensorMap_id A
  map_comp φ ψ hφ hψ A := by
    rw [permuteTensor_comp_of_equiv]
    refine (permuteTensor_congr (Equiv.ofBijective _ _)
        ((Equiv.ofBijective ψ (bijective_of_admits hψ)).trans
        (Equiv.ofBijective φ (bijective_of_admits hφ))) (fun _ => rfl) _).trans ?_
    apply permuteTensor_ext
    intro j
    simp
    rfl
  naturality φ hφ A B f := by
    rw [finTensorMap_permuteTensor, permuteTensor_finTensorMap]
    apply permuteTensor_ext
    intro j
    simp

/-- The image of `swapFinMap` is the braiding. -/
theorem symmetricBijectionRearrangement_swap (A B : D) :
    (symmetricBijectionRearrangement D).map swapFinMap swapFinMap_bijective ![A, B] =
      (A ◁ (ρ_ B).hom) ≫ (β_ A B).hom ≫ (B ◁ (ρ_ A).inv) := by
  change permuteTensor (Equiv.ofBijective swapFinMap _) (fun j => 𝟙 _) = _
  refine (permuteTensor_succ (D := D) _ _).trans ?_
  rw [permuteTensor_fin_one]
  change ((A ◁ 𝟙 _) ≫ frontSwap A B (𝟙_ D)) ≫
    (𝟙 B ⊗ₘ ((eqToHom (rfl : A = A) ≫ eqToHom (rfl : A = A) ≫ 𝟙 A) ⊗ₘ 𝟙 (𝟙_ D))) = _
  simp [frontSwap]

/-- Every symmetric monoidal category has a rearrangement structure for the bijections of
Fin whose image of the swap is the braiding. -/
theorem symmetricHasBijectionRearrangements : SymmetricHasBijectionRearrangements.{v, u} :=
  fun D _ _ _ => ⟨symmetricBijectionRearrangement D, symmetricBijectionRearrangement_swap D⟩

/-- A Fin map admitted at the injection level is injective. -/
theorem injective_of_admits {m n : ℕ} {φ : Fin m → Fin n} (h : FinMapLevel.injections.admits φ) :
    Function.Injective φ := h

/-- The rearrangement structure for the injections of Fin of a symmetric monoidal category with
a natural deletion, WWM's $[\varphi]_A$ for an injection $\varphi$. The inputs outside the
image of $\varphi$ are deleted with `del`. -/
def deletionInjectionRearrangement (del : ∀ A : D, A ⟶ 𝟙_ D)
    (hdel : ∀ {A B : D} (f : A ⟶ B), f ≫ del B = del A) :
    RearrangementStructure .injections D where
  map φ hφ A := injectTensor del ⟨φ, injective_of_admits hφ⟩ (fun j => 𝟙 (A (φ j)))
  map_id A := by
    refine (injectTensor_congr del ⟨_, _⟩ (Function.Embedding.refl _) (fun _ => rfl) _).trans
      ((injectTensor_refl del (A := A) (B := A) _).trans ?_)
    refine Eq.trans ?_ (finTensorMap_id A)
    exact congrArg finTensorMap (funext fun j => Category.comp_id _)
  map_comp φ ψ hφ hψ A := by
    rw [injectTensor_comp hdel]
    refine (injectTensor_congr del ⟨_, _⟩ ((⟨ψ, injective_of_admits hψ⟩ : _ ↪ _).trans
        ⟨φ, injective_of_admits hφ⟩) (fun _ => rfl) _).trans ?_
    apply injectTensor_ext
    intro j
    simp
    rfl
  naturality φ hφ A B f := by
    rw [finTensorMap_injectTensor hdel, injectTensor_finTensorMap hdel]
    apply injectTensor_ext
    intro j
    simp

/-- The image of `deleteFinMap` is the deletion. -/
theorem deletionInjectionRearrangement_delete (del : ∀ A : D, A ⟶ 𝟙_ D)
    (hdel : ∀ {A B : D} (f : A ⟶ B), f ≫ del B = del A) (A : D) :
    (deletionInjectionRearrangement D del hdel).map deleteFinMap deleteFinMap_injective
      (fun _ : Fin 1 => A) = del A ▷ 𝟙_ D ≫ (λ_ _).hom := by
  change (del A ⊗ₘ 𝟙 (𝟙_ D)) ≫ (λ_ _).hom = _
  rw [tensorHom_id]

/-- Every symmetric monoidal category with a deletion natural in every morphism has a
rearrangement structure for the injections of Fin whose image of `! : 0 → 1` is the
deletion. -/
theorem naturalDeletionHasInjectionRearrangements :
    NaturalDeletionHasInjectionRearrangements.{v, u} :=
  fun D _ _ _ del hdel => ⟨deletionInjectionRearrangement D del hdel,
    deletionInjectionRearrangement_delete D del hdel⟩

end LeanNCD
