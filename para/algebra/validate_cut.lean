/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.CutsTie

/-!
# Checks of the cut functors

Each `example` computes the cuts of a small taped expression with the lemmas of
`para/algebra/Cut.lean`. The first section is the worked example of
the paper in miniature, on three chains with the transfers `α` and `γ`.
The second is seeded dropout from the paper, on a seed chain
and a main chain of a heterogeneous taped category. A base morphism is given as an abstract
family of morphisms, one on each chain, and its cut on the chain `j` is its component `j`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

section WorkedExample

variable {C : Type} [Category C] [MonoidalCategory C] [SymmetricCategory C]
variable (α γ : UID) (P R : C)

example : (Taped.cut (I := Fin 3) (C := C) 0).Monoidal := inferInstance

example : (Taped.cut 0).map (Taped.transfer α (by decide : (0 : Fin 3) ≠ 1) P) =
    GB.drop α P :=
  (Taped.cut_map_transfer_source _ _ _).trans (by
    calc _ = 𝟙 _ ≫ GB.drop α P ≫ 𝟙 _ := rfl
      _ = _ := by rw [Category.id_comp, Category.comp_id])

example : (Taped.cut 1).map (Taped.transfer α (by decide : (0 : Fin 3) ≠ 1) P) =
    GB.grab α P :=
  (Taped.cut_map_transfer_target _ _ _).trans (by
    calc _ = 𝟙 _ ≫ GB.grab α P ≫ 𝟙 _ := rfl
      _ = _ := by rw [Category.id_comp, Category.comp_id])

example : (Taped.cut 2).map (Taped.transfer α (by decide : (0 : Fin 3) ≠ 1) P) =
    𝟙 (GB.of (𝟙_ C)) :=
  (Taped.cut_map_transfer_other _ _ _ (by decide) (by decide)).trans rfl

example : (Taped.cut 0).map (Taped.transfer α (by decide : (0 : Fin 3) ≠ 1) P) ≠
    (Taped.cut 0).map (Taped.transfer γ (by decide : (0 : Fin 3) ≠ 1) P) ↔ α ≠ γ :=
  not_congr (FreeTapedCategory.cut_map_transfer_source_eq_iff (C := fun _ => C) α γ
    (by decide) P P _)

/-- The expression $F ; (\tau^\alpha_{0,1}(P) \otimes \tau^\gamma_{1,2}(R)) ; G$ on three
chains. The base morphism `F` writes `P` on the chain `0` and `R` on the chain `1`. The
transfer `α` carries `P` to the chain `1` and the transfer `γ` carries `R` to the chain `2`.
The base morphism `G` reads them there. Its cuts are a drop of `α` on the chain `0`, a grab
of `α` beside a drop of `γ` on the chain `1`, and a grab of `γ` on the chain `2`. -/
example (X Y : Fin 3 → C)
    (F : X ⟶ onChain (C := fun _ => C) 0 P ⊗ onChain (C := fun _ => C) 1 R)
    (G : onChain (C := fun _ => C) 1 P ⊗ onChain (C := fun _ => C) 2 R ⟶ Y) :
    let e : (⟨X⟩ : Taped (Fin 3) C) ⟶ ⟨Y⟩ :=
      FreeTapedCategory.baseHom (Y := ⟨_⟩) F ≫
        (Taped.transfer α (by decide : (0 : Fin 3) ≠ 1) P ⊗ₘ
          Taped.transfer γ (by decide : (1 : Fin 3) ≠ 2) R) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) G
    (Taped.cut 0).map e = GB.base.map (F 0) ≫ (GB.drop α P ⊗ₘ 𝟙 _) ≫ GB.base.map (G 0) ∧
    (Taped.cut 1).map e = GB.base.map (F 1) ≫ (GB.grab α P ⊗ₘ GB.drop γ R) ≫
      GB.base.map (G 1) ∧
    (Taped.cut 2).map e = GB.base.map (F 2) ≫ (𝟙 _ ⊗ₘ GB.grab γ R) ≫ GB.base.map (G 2) := by
  have dropα : (FreeTapedCategory.cut 0).map
      (Taped.transfer (C := C) α (by decide : (0 : Fin 3) ≠ 1) P) = GB.drop α P :=
    (Taped.cut_map_transfer_source _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.drop α P ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  have grabα : (FreeTapedCategory.cut 1).map
      (Taped.transfer (C := C) α (by decide : (0 : Fin 3) ≠ 1) P) = GB.grab α P :=
    (Taped.cut_map_transfer_target _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.grab α P ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  have otherα : (FreeTapedCategory.cut 2).map
      (Taped.transfer (C := C) α (by decide : (0 : Fin 3) ≠ 1) P) = 𝟙 _ :=
    (Taped.cut_map_transfer_other _ _ _ (by decide) (by decide)).trans rfl
  have otherγ : (FreeTapedCategory.cut 0).map
      (Taped.transfer (C := C) γ (by decide : (1 : Fin 3) ≠ 2) R) = 𝟙 _ :=
    (Taped.cut_map_transfer_other _ _ _ (by decide) (by decide)).trans rfl
  have dropγ : (FreeTapedCategory.cut 1).map
      (Taped.transfer (C := C) γ (by decide : (1 : Fin 3) ≠ 2) R) = GB.drop γ R :=
    (Taped.cut_map_transfer_source _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.drop γ R ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  have grabγ : (FreeTapedCategory.cut 2).map
      (Taped.transfer (C := C) γ (by decide : (1 : Fin 3) ≠ 2) R) = GB.grab γ R :=
    (Taped.cut_map_transfer_target _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.grab γ R ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Taped.cut, Functor.map_comp, FreeTapedCategory.cut_map_baseHom,
      FreeTapedCategory.cut_map_tensorHom_eq]
    first
    | rw [dropα, otherγ] | rw [grabα, dropγ] | rw [otherα, grabγ]
    rfl

example (P : C) : CutsTie (OneWayTaped.transfer α P) := cutsTie_transfer α P

example (X Y : Fin 2 → C) (f : X ⟶ Y) :
    CutsTie (FreeTapedCategory.base.map f : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩) :=
  cutsTie_base f

example : CutsTieConjecture C := cutsTie C

/-- A base morphism `F` writes `P` on the chain `0` beside `R` on the chain `1`, the
transfer `α` carries `P` to the chain `1`, and a base morphism `G` reads `P` and `R` there.
The glue of the expression is the tie of its two cuts. -/
example (X Y : Fin 2 → C) (F : X ⟶ onChain (C := fun _ => C) 0 P ⊗ onChain (C := fun _ => C) 1 R)
    (G : onChain (C := fun _ => C) 1 P ⊗ onChain (C := fun _ => C) 1 R ⟶ Y) :
    CutsTie (FreeTapedCategory.baseHom (Y := ⟨_⟩) F ≫
      (OneWayTaped.transfer α P ▷ (⟨onChain (C := fun _ => C) 1 R⟩ : OneWayTaped C)) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) G) :=
  cutsTie C _

/-- Two transfers of one slot name side by side. The cuts do not say which drop goes to which
grab, and `CutsTie` asserts only that some matching of the tapes by name gives the glue. -/
example : CutsTie (OneWayTaped.transfer α P ⊗ₘ OneWayTaped.transfer α P) := cutsTie C _

end WorkedExample

section SeededDropout

variable {C : Fin 2 → Type} [∀ i, Category (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, SymmetricCategory (C i)] {D : Type} [Category D] (F : ∀ i, C i ⥤ D)

/-- Seeded dropout on two chains, the seed chain `0` and the main chain `1`. The base
morphism `bernoulli` samples a seed `bit₀` on the seed chain and passes the input `Rm` along
the main chain. The transfer `α` carries the seed to the main chain, where it arrives as
`bit₁`, with $F_0(\mathrm{bit}_0) = F_1(\mathrm{bit}_1)$. The base morphism `dropout` is the
deterministic dropout on the main chain. The cut on the seed chain is the Bernoulli
followed by the drop of `α`. The cut on the main chain is the grab of `α` followed by the
deterministic dropout. -/
example (α : UID) (bit₀ : C 0) (bit₁ : C 1) (Rm : C 1) (h : (F 0).obj bit₀ = (F 1).obj bit₁)
    (X Y : ∀ i, C i) (bernoulli : X ⟶ onChain 0 bit₀ ⊗ onChain 1 Rm)
    (dropout : onChain 1 bit₁ ⊗ onChain 1 Rm ⟶ Y) :
    let e : (⟨X⟩ : HeterogeneousTaped F) ⟶ ⟨Y⟩ :=
      FreeTapedCategory.baseHom (Y := ⟨_⟩) bernoulli ≫
        (HeterogeneousTaped.transfer F α bit₀ bit₁ h ▷ ⟨onChain 1 Rm⟩) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) dropout
    (HeterogeneousTaped.cut F 0).map e =
        GB.base.map (bernoulli 0) ≫ (GB.drop α bit₀ ▷ _) ≫ GB.base.map (dropout 0) ∧
      (HeterogeneousTaped.cut F 1).map e =
        GB.base.map (bernoulli 1) ≫ (GB.grab α bit₁ ▷ _) ≫ GB.base.map (dropout 1) := by
  have dropα : (FreeTapedCategory.cut 0).map
      (HeterogeneousTaped.transfer F α bit₀ bit₁ h) = GB.drop α bit₀ :=
    (HeterogeneousTaped.cut_map_transfer_source F α (by decide) _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.drop α bit₀ ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  have grabα : (FreeTapedCategory.cut 1).map
      (HeterogeneousTaped.transfer F α bit₀ bit₁ h) = GB.grab α bit₁ :=
    (HeterogeneousTaped.cut_map_transfer_target F α (by decide) _ _ _).trans (by
      calc _ = 𝟙 _ ≫ GB.grab α bit₁ ≫ 𝟙 _ := rfl
        _ = _ := by rw [Category.id_comp, Category.comp_id])
  refine ⟨?_, ?_⟩ <;>
  · simp only [HeterogeneousTaped.cut, Functor.map_comp, FreeTapedCategory.cut_map_baseHom,
      ← tensorHom_id, FreeTapedCategory.cut_map_tensorHom_eq, Functor.map_id]
    first | rw [dropα] | rw [grabα]
    rfl

end SeededDropout

end LeanNCD
