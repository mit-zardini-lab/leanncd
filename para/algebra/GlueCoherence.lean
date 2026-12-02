/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.Lift
import para.algebra.Glue

/-!
# Coherence of the product of chains with the lift

*Models are Morphisms* (the paper, section "Broadcasting the
Taped Category") says that a broadcast is distributive over tapes. In the formalization the
statement is that the glue of the inner broadcast is the lift of the glue, and the
comparison between the two is `chainProductLiftIso`. Its components combine
`liftComparison`, the isomorphism $G([X; n]) \cong [G(X); n]$ of a strong monoidal functor,
on each chain with the structure isomorphism of the lift between the chains.

The comparison is natural at a transfer, by `chainProduct_map_onChainMapIso_chain`, for
any braided target. It is compatible with the products of the two functors, by
`chainProductLiftIso_μ`, when the braiding of the target is symmetric and every functor of
a chain preserves the braiding. The two hypotheses are the propositions
`BraidingSymmetric` and `PreservesBraiding`, which stand in for Mathlib's classes
`SymmetricCategory` and `Functor.Braided` to avoid a second instance of the braiding or of
the monoidal structure of a functor.

The following hand argument suggests that the hypothesis on the target cannot be dropped. It
is not a theorem of the formalization. Take two chains and two copies. The product structure
of the glue of the lift passes the first copy of the second chain of one factor across the
second copy of the first chain of the other factor and back again. The lift of the glue
does not cross those two copies at all. The two sides therefore differ by a double braiding,
which is the identity only when the braiding is symmetric. For the same reason the lift
preserves the braiding when the braiding is symmetric, `liftFunctor_preservesBraiding`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v' u'

section LiftStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The product structure of the lift over an axis of size `0` is the left unitor of the
unit. -/
@[simp]
theorem liftFunctor_zero_μ (X Y : C) : μ (liftFunctor C 0) X Y = (λ_ (𝟙_ C)).hom := rfl

@[simp]
theorem liftFunctor_zero_δ (X Y : C) : δ (liftFunctor C 0) X Y = (λ_ (𝟙_ C)).inv := rfl

@[simp]
theorem liftFunctor_zero_ε : ε (liftFunctor C 0) = 𝟙 (𝟙_ C) := rfl

@[simp]
theorem liftFunctor_zero_η : η (liftFunctor C 0) = 𝟙 (𝟙_ C) := rfl

/-- The product structure of the lift over an axis of size `n + 1` interleaves the lift
over `n` with the last copy by `tensorμ`. -/
@[simp]
theorem liftFunctor_succ_μ (n : Nat) (X Y : C) :
    μ (liftFunctor C (n + 1)) X Y =
      tensorμ _ _ _ _ ≫ (μ (liftFunctor C n) X Y ▷ (X ⊗ Y)) := by
  change μ (Functor.prod' (liftFunctor C n) (𝟭 C) ⋙ tensor C) X Y = _
  rw [Functor.LaxMonoidal.comp_μ]
  simp [tensorHom_id]

@[simp]
theorem liftFunctor_succ_δ (n : Nat) (X Y : C) :
    δ (liftFunctor C (n + 1)) X Y =
      (δ (liftFunctor C n) X Y ▷ (X ⊗ Y)) ≫ tensorδ _ _ _ _ := by
  change δ (Functor.prod' (liftFunctor C n) (𝟭 C) ⋙ tensor C) X Y = _
  rw [Functor.OplaxMonoidal.comp_δ]
  simp [tensorHom_id]

@[simp]
theorem liftFunctor_succ_ε (n : Nat) :
    ε (liftFunctor C (n + 1)) = (λ_ (𝟙_ C)).inv ≫ (ε (liftFunctor C n) ▷ 𝟙_ C) := by
  change ε (Functor.prod' (liftFunctor C n) (𝟭 C) ⋙ tensor C) = _
  rw [Functor.LaxMonoidal.comp_ε]
  simp [tensorHom_id]

@[simp]
theorem liftFunctor_succ_η (n : Nat) :
    η (liftFunctor C (n + 1)) = (η (liftFunctor C n) ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
  change η (Functor.prod' (liftFunctor C n) (𝟭 C) ⋙ tensor C) = _
  rw [Functor.OplaxMonoidal.comp_η]
  simp [tensorHom_id]

end LiftStructure

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A lax monoidal functor between braided categories preserves the braiding. The
proposition is the condition of Mathlib's `Functor.LaxBraided`, and it stands in for the
class `Functor.Braided` of a strong monoidal functor. A hypothesis `[(F i).Braided]` would
bring a second instance of `(F i).Monoidal` beside the one the glue already uses, and the
two instances would not be definitionally equal. The proposition keeps the one monoidal
structure and assumes only the equation. -/
def PreservesBraiding {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [BraidedCategory E]
    (G : E ⥤ C) [G.LaxMonoidal] : Prop :=
  ∀ X Y : E, μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X

/-- The braiding of `C` is symmetric. The proposition is the condition of Mathlib's
`SymmetricCategory`, and it stands in for that class. A hypothesis `[SymmetricCategory C]`
would bring a second instance of `BraidedCategory C` beside the one in context, and the two
instances would not be definitionally equal. The proposition keeps the one braiding and
assumes only the equation. -/
def BraidingSymmetric (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    Prop :=
  ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- The braiding of a symmetric monoidal category is symmetric. -/
theorem BraidingSymmetric.of_symmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : BraidingSymmetric C :=
  SymmetricCategory.symmetry

/-- The identity functor preserves the braiding. -/
theorem PreservesBraiding.id : PreservesBraiding (𝟭 C) := fun X Y => by
  simp

/-- In a symmetric category the interleaving `tensorμ` commutes with the braiding, so the
monoidal product is a braided functor. -/
theorem tensorμ_braiding (hC : BraidingSymmetric C) (A B A' B' : C) :
    tensorμ A B A' B' ≫ ((β_ A A').hom ⊗ₘ (β_ B B').hom) =
      (β_ (A ⊗ B) (A' ⊗ B')).hom ≫ tensorμ A' B' A B := by
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ B A').hom ▷ B' ⊗≫ (A ⊗ A') ◁ (β_ B B').hom ≫
        (β_ A A').hom ▷ (B' ⊗ B) := by
          rw [← tensorHom_def']; unfold tensorμ; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ B A').hom ▷ B' ⊗≫ A ◁ A' ◁ (β_ B B').hom ⊗≫ (β_ A A').hom ▷ B' ▷ B ⊗≫
        A' ◁ ((β_ A B').hom ≫ (β_ B' A).hom) ▷ B ⊗≫ 𝟙 _ := by
          rw [hC]; monoidal
    _ = _ := by
          rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
            BraidedCategory.braiding_tensor_right_hom]
          unfold tensorμ; monoidal

/-- In a symmetric category the lift over an axis of size `n` preserves the braiding. -/
theorem liftFunctor_preservesBraiding (hC : BraidingSymmetric C) :
    ∀ n, PreservesBraiding (liftFunctor C n)
  | 0 => fun X Y => by
      simp only [liftFunctor_zero_μ, liftFunctor_zero_map, Category.comp_id, liftFunctor_zero_obj,
        braiding_tensorUnit_left, unitors_equal, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
  | n + 1 => fun X Y => by
      have ih := liftFunctor_preservesBraiding hC n X Y
      have h := tensorμ_braiding hC ((liftFunctor C n).obj X) X ((liftFunctor C n).obj Y) Y
      rw [liftFunctor_succ_μ, liftFunctor_succ_μ]
      change (tensorμ _ _ _ _ ≫ μ (liftFunctor C n) X Y ▷ (X ⊗ Y)) ≫
          ((liftFunctor C n).map (β_ X Y).hom ⊗ₘ (β_ X Y).hom) =
        (β_ ((liftFunctor C n).obj X ⊗ X) ((liftFunctor C n).obj Y ⊗ Y)).hom ≫
          tensorμ _ _ _ _ ≫ μ (liftFunctor C n) Y X ▷ (Y ⊗ X)
      rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ih,
        show ((β_ _ _).hom ≫ μ (liftFunctor C n) Y X) ⊗ₘ (β_ X Y).hom =
          ((β_ _ _).hom ⊗ₘ (β_ X Y).hom) ≫ (μ (liftFunctor C n) Y X ⊗ₘ 𝟙 _) by
            rw [tensorHom_comp_tensorHom, Category.comp_id],
        reassoc_of% h, tensorHom_id]

end Symmetric

section BraidedFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {E : Type u'} [Category.{v'} E] [MonoidalCategory E] [BraidedCategory E]

/-- A lax monoidal functor that preserves the braiding preserves the interleaving
`tensorμ`. -/
theorem PreservesBraiding.tensorμ_μ {G : E ⥤ C} [G.LaxMonoidal] (hG : PreservesBraiding G)
    (W X Y Z : E) :
    tensorμ (G.obj W) (G.obj X) (G.obj Y) (G.obj Z) ≫ (μ G W Y ⊗ₘ μ G X Z) ≫
        μ G (W ⊗ Y) (X ⊗ Z) =
      (μ G W X ⊗ₘ μ G Y Z) ≫ μ G (W ⊗ X) (Y ⊗ Z) ≫ G.map (tensorμ W X Y Z) := by
  let _ : G.LaxBraided := { braided := hG }
  exact tensorμ_comp_μ_tensorHom_μ_comp_μ G W X Y Z

/-- A strong monoidal functor that preserves the braiding preserves the interleaving
`tensorμ`, in the form that conjugates the image of `tensorμ` by the structure
isomorphisms. -/
theorem PreservesBraiding.μ_map_tensorμ_δ {G : E ⥤ C} [G.Monoidal] (hG : PreservesBraiding G)
    (W X Y Z : E) :
    μ G (W ⊗ X) (Y ⊗ Z) ≫ G.map (tensorμ W X Y Z) ≫ δ G (W ⊗ Y) (X ⊗ Z) =
      (δ G W X ⊗ₘ δ G Y Z) ≫ tensorμ (G.obj W) (G.obj X) (G.obj Y) (G.obj Z) ≫
        (μ G W Y ⊗ₘ μ G X Z) := by
  have h := hG.tensorμ_μ W X Y Z
  rw [← cancel_epi (μ G W X ⊗ₘ μ G Y Z), ← cancel_mono (μ G (W ⊗ Y) (X ⊗ Z))]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [h, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ,
    id_tensorHom_id, Category.id_comp]

end BraidedFunctor

section ChainProductStructure

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- The product structure of the product of one chain is that of its functor. -/
@[simp]
theorem chainProduct_nil_μ (i : I) (X Y : ∀ i, C i) :
    μ (chainProduct F i []) X Y = μ (F i) (X i) (Y i) := by
  change μ (Pi.eval C i ⋙ F i) X Y = _
  rw [Functor.LaxMonoidal.comp_μ]
  erw [Functor.map_id, Category.comp_id]
  rfl

omit [∀ i, MonoidalCategory (C i)] [∀ i, (F i).Monoidal] in
/-- The product of one chain sends a family of morphisms to the image of its component. -/
theorem chainProduct_nil_map (i : I) {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (chainProduct F i []).map f = (F i).map (f i) := rfl

/-- The product structure of `chainProduct` interleaves the first chain with the rest by
`tensorμ`. -/
@[simp]
theorem chainProduct_cons_μ (i j : I) (l : List I) (X Y : ∀ i, C i) :
    μ (chainProduct F i (j :: l)) X Y =
      tensorμ _ _ _ _ ≫ (μ (F i) (X i) (Y i) ⊗ₘ μ (chainProduct F j l) X Y) := by
  change μ ((Pi.eval C i ⋙ F i).prod' (chainProduct F j l) ⋙ tensor D) X Y = _
  rw [Functor.LaxMonoidal.comp_μ]
  simp only [tensor_μ, tensor_map]
  congr 2
  · rw [Functor.prod'_μ_fst, Functor.LaxMonoidal.comp_μ]
    erw [Functor.map_id, Category.comp_id]
    rfl
  · rw [Functor.prod'_μ_snd]

end ChainProductStructure

section Comparison

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A strong monoidal functor commutes with the lift up to isomorphism,
$G([X; n]) \cong [G(X); n]$, through its structure isomorphisms. -/
def liftComparison {E : Type u} [Category.{v} E] [MonoidalCategory E] (G : E ⥤ D)
    [G.Monoidal] : ∀ n, liftFunctor E n ⋙ G ≅ G ⋙ liftFunctor D n
  | 0 => NatIso.ofComponents (fun _ => (Functor.Monoidal.εIso G).symm)
      (fun f => by simp [liftFunctor, constUnitFunctor])
  | n + 1 => NatIso.ofComponents
      (fun X => (Functor.Monoidal.μIso G _ _).symm ≪≫
        tensorIso ((liftComparison G n).app X) (Iso.refl _))
      (fun f => by
        simp only [Functor.comp_map, liftFunctor_succ_map, Functor.Monoidal.map_tensor,
          Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom, Iso.refl_hom,
          Category.assoc, Functor.comp_obj, liftFunctor_succ_obj, Iso.app_hom]
        erw [Functor.Monoidal.μ_δ_assoc]
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
        congr 2
        · exact (liftComparison G n).hom.naturality f
        · simp)

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (G : E ⥤ D) [G.Monoidal]

@[simp]
theorem liftComparison_zero_hom_app (X : E) : (liftComparison G 0).hom.app X = η G := rfl

@[simp]
theorem liftComparison_succ_hom_app (n : Nat) (X : E) :
    (liftComparison G (n + 1)).hom.app X =
      δ G _ _ ≫ ((liftComparison G n).hom.app X ▷ G.obj X) := by
  change δ G _ _ ≫ ((liftComparison G n).hom.app X ⊗ₘ 𝟙 _) = _
  rw [tensorHom_id]
  rfl

variable [BraidedCategory E] [BraidedCategory D]

/-- `liftComparison` is compatible with the unit of the two lifts. -/
theorem liftComparison_η : ∀ n,
    G.map (η (liftFunctor E n)) ≫ η G =
      (liftComparison G n).hom.app (𝟙_ E) ≫ (liftFunctor D n).map (η G) ≫ η (liftFunctor D n)
  | 0 => by simp
  | n + 1 => by
      have ih := liftComparison_η n
      simp only [liftFunctor_succ_η, liftComparison_succ_hom_app, liftFunctor_succ_map]
      dsimp only [liftFunctor_succ_obj, Functor.comp_obj]
      rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor]
      simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
      rw [← leftUnitor_naturality, ← comp_whiskerRight_assoc, ih]
      simp only [tensorHom_def, comp_whiskerRight, Category.assoc, whisker_exchange_assoc]

/-- When `G` preserves the braiding, `liftComparison` is compatible with the products of the
two lifts, so it is a monoidal natural transformation. -/
theorem liftComparison_μ (hG : PreservesBraiding G) : ∀ n (X Y : E),
    μ G _ _ ≫ G.map (μ (liftFunctor E n) X Y) ≫ (liftComparison G n).hom.app (X ⊗ Y) =
      ((liftComparison G n).hom.app X ⊗ₘ (liftComparison G n).hom.app Y) ≫
        μ (liftFunctor D n) (G.obj X) (G.obj Y) ≫ (liftFunctor D n).map (μ G X Y)
  | 0, X, Y => by
      change μ G (𝟙_ E) (𝟙_ E) ≫ G.map (λ_ (𝟙_ E)).hom ≫ η G =
        (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ D)).hom ≫ 𝟙 _
      rw [Category.comp_id, Functor.Monoidal.map_leftUnitor, Category.assoc, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality, tensorHom_def, Category.assoc]
  | n + 1, X, Y => by
      have ih := liftComparison_μ hG n X Y
      simp only [liftFunctor_succ_μ, liftComparison_succ_hom_app, liftFunctor_succ_map]
      dsimp only [liftFunctor_succ_obj, Functor.comp_obj]
      set LX := (liftFunctor E n).obj X
      set LY := (liftFunctor E n).obj Y
      set c := (liftComparison G n).hom
      calc _ = (δ G LX X ⊗ₘ δ G LY Y) ≫ tensorμ (G.obj LX) (G.obj X) (G.obj LY) (G.obj Y) ≫
            ((μ G LX LY ≫ G.map (μ (liftFunctor E n) X Y) ≫ c.app (X ⊗ Y)) ⊗ₘ μ G X Y) := by
            rw [Functor.map_comp, Functor.Monoidal.map_whiskerRight]
            simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
            rw [reassoc_of% (hG.μ_map_tensorμ_δ LX X LY Y)]
            simp only [← comp_whiskerRight, tensorHom_def, Category.assoc]
            simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc,
              whisker_exchange]
            rfl
          _ = (δ G LX X ⊗ₘ δ G LY Y) ≫ tensorμ (G.obj LX) (G.obj X) (G.obj LY) (G.obj Y) ≫
            (((c.app X ⊗ₘ c.app Y) ≫ μ (liftFunctor D n) (G.obj X) (G.obj Y) ≫
              (liftFunctor D n).map (μ G X Y)) ⊗ₘ μ G X Y) := by rw [ih]
          _ = ((δ G LX X ≫ c.app X ▷ G.obj X) ⊗ₘ (δ G LY Y ≫ c.app Y ▷ G.obj Y)) ≫
              (tensorμ ((liftFunctor D n).obj (G.obj X)) (G.obj X)
                ((liftFunctor D n).obj (G.obj Y)) (G.obj Y) ≫
              (μ (liftFunctor D n) (G.obj X) (G.obj Y) ▷ (G.obj X ⊗ G.obj Y))) ≫
              ((liftFunctor D n).map (μ G X Y) ⊗ₘ μ G X Y) := by
            rw [Category.assoc (tensorμ _ _ _ _), ← tensorHom_comp_tensorHom, ← tensorHom_id,
              ← tensorHom_id, Category.assoc,
              reassoc_of% (tensorμ_natural (c.app X) (𝟙 (G.obj X)) (c.app Y) (𝟙 (G.obj Y)))]
            simp only [← tensorHom_id, tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp]
            rfl

end Comparison

section LiftInterleave

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- In a symmetric category the structure morphisms of the lift commute with the
interleaving `tensorμ`, after any pair of morphisms. -/
theorem liftFunctor_μ_interleave (hD : BraidingSymmetric D) (n : Nat) {A B A' B' P Q : D}
    (u : A ⊗ A' ⟶ P) (v : B ⊗ B' ⟶ Q) :
    tensorμ _ _ _ _ ≫ ((μ (liftFunctor D n) A A' ≫ (liftFunctor D n).map u) ⊗ₘ
        (μ (liftFunctor D n) B B' ≫ (liftFunctor D n).map v)) ≫ μ (liftFunctor D n) P Q =
      (μ (liftFunctor D n) A B ⊗ₘ μ (liftFunctor D n) A' B') ≫ μ (liftFunctor D n) _ _ ≫
        (liftFunctor D n).map (tensorμ A B A' B' ≫ (u ⊗ₘ v)) := by
  rw [← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural,
    reassoc_of% ((liftFunctor_preservesBraiding hD n).tensorμ_μ A B A' B'), Functor.map_comp]

/-- The step of the induction that shows `chainProductLiftIso` monoidal: two families
compatible with the products of the lift give a compatible family on the product of their
sources, interleaved by `tensorμ`. -/
theorem liftFunctor_μ_interleave_step (hD : BraidingSymmetric D) (n : Nat)
    {A A' A₁ A₂ B B' B₁ B₂ P P' P₂ Q Q' Q₂ : D}
    (x₁ : A ⊗ A' ⟶ A₁) (x₂ : A₁ ⟶ A₂) (y₁ : B ⊗ B' ⟶ B₁) (y₂ : B₁ ⟶ B₂)
    (a : A ⟶ (liftFunctor D n).obj P) (a' : A' ⟶ (liftFunctor D n).obj P')
    (a₂ : A₂ ⟶ (liftFunctor D n).obj P₂)
    (b : B ⟶ (liftFunctor D n).obj Q) (b' : B' ⟶ (liftFunctor D n).obj Q')
    (b₂ : B₂ ⟶ (liftFunctor D n).obj Q₂)
    (u : P ⊗ P' ⟶ P₂) (v : Q ⊗ Q' ⟶ Q₂)
    (hx : x₁ ≫ x₂ ≫ a₂ = (a ⊗ₘ a') ≫ μ (liftFunctor D n) P P' ≫ (liftFunctor D n).map u)
    (hy : y₁ ≫ y₂ ≫ b₂ = (b ⊗ₘ b') ≫ μ (liftFunctor D n) Q Q' ≫ (liftFunctor D n).map v) :
    (tensorμ A B A' B' ≫ (x₁ ⊗ₘ y₁)) ≫ (x₂ ⊗ₘ y₂) ≫ (a₂ ⊗ₘ b₂) ≫ μ (liftFunctor D n) P₂ Q₂ =
      (((a ⊗ₘ b) ≫ μ (liftFunctor D n) P Q) ⊗ₘ ((a' ⊗ₘ b') ≫ μ (liftFunctor D n) P' Q')) ≫
        μ (liftFunctor D n) _ _ ≫ (liftFunctor D n).map (tensorμ P Q P' Q' ≫ (u ⊗ₘ v)) := by
  calc _ = tensorμ A B A' B' ≫ ((x₁ ≫ x₂ ≫ a₂) ⊗ₘ (y₁ ≫ y₂ ≫ b₂)) ≫
        μ (liftFunctor D n) P₂ Q₂ := by
          simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    _ = ((a ⊗ₘ b) ⊗ₘ (a' ⊗ₘ b')) ≫ tensorμ _ _ _ _ ≫
        ((μ (liftFunctor D n) P P' ≫ (liftFunctor D n).map u) ⊗ₘ
          (μ (liftFunctor D n) Q Q' ≫ (liftFunctor D n).map v)) ≫ μ (liftFunctor D n) P₂ Q₂ := by
          rw [hx, hy, ← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc]
    _ = _ := by
          rw [liftFunctor_μ_interleave hD, tensorHom_comp_tensorHom_assoc]

end LiftInterleave

section ChainProductLift

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, BraidedCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (n : Nat)

/-- The product of the lifted chains is the lift of the product of the chains,
$\prod_i F_i([X_i; n]) \cong [\prod_i F_i(X_i); n]$, through `liftComparison` on each
chain and `liftTensorIso` between them. It is natural in the family `X`. -/
def chainProductLiftIso : ∀ (i : I) (l : List I),
    Functor.pi' (fun j => Pi.eval C j ⋙ liftFunctor (C j) n) ⋙ chainProduct F i l ≅
      chainProduct F i l ⋙ liftFunctor D n
  | i, [] => NatIso.ofComponents (fun X => (liftComparison (F i) n).app (X i))
      (fun f => (liftComparison (F i) n).hom.naturality (f i))
  | i, j :: l => NatIso.ofComponents
      (fun X => tensorIso ((liftComparison (F i) n).app (X i))
        ((chainProductLiftIso j l).app X) ≪≫ liftTensorIso n _ _)
      (fun {X Y} f => by
        have h1 := (liftComparison (F i) n).hom.naturality (f i)
        have h2 := (chainProductLiftIso j l).hom.naturality f
        simp only [Functor.comp_map, Functor.comp_obj] at h1 h2
        change ((F i).map (lift n (f i)) ⊗ₘ
            (chainProduct F j l).map ((Functor.pi' _).map f)) ≫
            (((liftComparison (F i) n).hom.app (Y i) ⊗ₘ (chainProductLiftIso j l).hom.app Y) ≫
              Functor.LaxMonoidal.μ (liftFunctor D n) _ _) =
          (((liftComparison (F i) n).hom.app (X i) ⊗ₘ (chainProductLiftIso j l).hom.app X) ≫
              Functor.LaxMonoidal.μ (liftFunctor D n) _ _) ≫
            (liftFunctor D n).map ((F i).map (f i) ⊗ₘ (chainProduct F j l).map f)
        rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, h1, h2])

omit [∀ i, BraidedCategory (C i)] in
@[simp]
theorem chainProductLiftIso_nil_hom_app (i : I) (X : ∀ i, C i) :
    (chainProductLiftIso F n i []).hom.app X = (liftComparison (F i) n).hom.app (X i) := rfl

omit [∀ i, BraidedCategory (C i)] in
@[simp]
theorem chainProductLiftIso_cons_hom_app (i j : I) (l : List I) (X : ∀ i, C i) :
    (chainProductLiftIso F n i (j :: l)).hom.app X =
      ((liftComparison (F i) n).hom.app (X i) ⊗ₘ (chainProductLiftIso F n j l).hom.app X) ≫
        μ (liftFunctor D n) _ _ := rfl

omit [BraidedCategory D] in
/-- The product structure of the chainwise lift, on the chain `k`, is that of the lift of
`C k`. -/
@[simp]
theorem piLift_μ (X Y : ∀ i, C i) (k : I) :
    μ (Functor.pi' (fun j => Pi.eval C j ⋙ liftFunctor (C j) n)) X Y k =
      μ (liftFunctor (C k) n) (X k) (Y k) := by
  rw [Pi.laxMonoidalPi'_μ, Functor.LaxMonoidal.comp_μ]
  erw [Functor.map_id, Category.comp_id]
  rfl

/-- `chainProductLiftIso` is compatible with the products of the two functors, when the
braiding of `D` is symmetric and every `F i` preserves the braiding. -/
theorem chainProductLiftIso_μ (hD : BraidingSymmetric D) (hF : ∀ i, PreservesBraiding (F i)) :
    ∀ (i : I) (l : List I) (X Y : ∀ i, C i),
    μ (chainProduct F i l) _ _ ≫
        (chainProduct F i l).map
          (μ (Functor.pi' (fun j => Pi.eval C j ⋙ liftFunctor (C j) n)) X Y) ≫
        (chainProductLiftIso F n i l).hom.app (X ⊗ Y) =
      ((chainProductLiftIso F n i l).hom.app X ⊗ₘ (chainProductLiftIso F n i l).hom.app Y) ≫
        μ (liftFunctor D n) _ _ ≫ (liftFunctor D n).map (μ (chainProduct F i l) X Y)
  | i, [], X, Y => by
      rw [chainProduct_nil_μ, chainProduct_nil_μ, chainProduct_nil_map, piLift_μ]
      exact liftComparison_μ (F i) (hF i) n (X i) (Y i)
  | i, j :: l, X, Y => by
      have ih := chainProductLiftIso_μ hD hF j l X Y
      simp only [chainProduct_cons_μ, chainProductLiftIso_cons_hom_app, chainProduct_map_cons,
        piLift_μ]
      dsimp only [Functor.comp_obj, Functor.pi'_obj, Pi.eval_obj, chainProduct_obj_cons]
      exact liftFunctor_μ_interleave_step hD n _ _ _ _ _ _ _ _ _ _ _ _
        (liftComparison_μ (F i) (hF i) n (X i) (Y i)) ih

end ChainProductLift

section UnitorLemmas

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable {D' : Type u} [Category.{v} D'] [MonoidalCategory D'] (G : D ⥤ D') [G.Monoidal]

/-- A strong monoidal functor sends the left unitor to the left unitor, through its
structure morphisms. -/
theorem μ_map_leftUnitor (X : D) :
    μ G (𝟙_ D) X ≫ G.map (λ_ X).hom = (η G ▷ G.obj X) ≫ (λ_ (G.obj X)).hom := by
  rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]

/-- A strong monoidal functor sends the right unitor to the right unitor, through its
structure morphisms. -/
theorem μ_map_rightUnitor (X : D) :
    μ G X (𝟙_ D) ≫ G.map (ρ_ X).hom = (G.obj X ◁ η G) ≫ (ρ_ (G.obj X)).hom := by
  rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]

/-- The step of the induction on the list of chains for `chainProductUnitIso`: removing
the unit of the first chain commutes with the comparison when removing the units of the
other chains does. -/
theorem chainProductUnit_step {A A₁ B B₁ : D'} {P₀ Q₀ : D} (x : A ⟶ A₁) (x₂ : A₁ ⟶ 𝟙_ D')
    (y : B ⟶ B₁)
    (y₂ : B₁ ⟶ 𝟙_ D') (a : A ⟶ G.obj P₀) (b : B ⟶ G.obj Q₀) (u : P₀ ⟶ 𝟙_ D)
    (v : Q₀ ⟶ 𝟙_ D) (hx : x ≫ x₂ = a ≫ G.map u ≫ η G) (hy : y ≫ y₂ = b ≫ G.map v ≫ η G) :
    (x ⊗ₘ y) ≫ ((x₂ ⊗ₘ y₂) ≫ (λ_ (𝟙_ D')).hom) =
      ((a ⊗ₘ b) ≫ μ G P₀ Q₀) ≫ G.map ((u ⊗ₘ v) ≫ (λ_ (𝟙_ D)).hom) ≫ η G := by
  rw [tensorHom_comp_tensorHom_assoc, hx, hy]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, reassoc_of% (μ_map_leftUnitor G (𝟙_ D)),
    ← leftUnitor_naturality]
  simp only [tensorHom_def, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whisker_exchange_assoc]

/-- The step of the induction on the list of chains for `chainProductChainIso` when the
first chain holds the unit. -/
theorem chainProductChain_step_ne {A A₁ B B₁ R₁ : D'} {P₀ Q₀ R : D} (x : A ⟶ A₁) (x₂ : A₁ ⟶ 𝟙_ D')
    (y : B ⟶ B₁) (y₂ : B₁ ⟶ R₁) (c : R₁ ⟶ G.obj R) (a : A ⟶ G.obj P₀) (b : B ⟶ G.obj Q₀)
    (u : P₀ ⟶ 𝟙_ D) (v : Q₀ ⟶ R) (hx : x ≫ x₂ = a ≫ G.map u ≫ η G)
    (hy : y ≫ y₂ ≫ c = b ≫ G.map v) :
    (x ⊗ₘ y) ≫ ((x₂ ⊗ₘ y₂) ≫ (λ_ R₁).hom) ≫ c =
      ((a ⊗ₘ b) ≫ μ G P₀ Q₀) ≫ G.map ((u ⊗ₘ v) ≫ (λ_ R).hom) := by
  rw [Category.assoc, ← leftUnitor_naturality, ← Category.assoc (x₂ ⊗ₘ y₂),
    ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    hx, Category.assoc, hy]
  simp only [Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, μ_map_leftUnitor]
  simp only [tensorHom_def, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whisker_exchange_assoc]

/-- The step of the induction on the list of chains for `chainProductChainIso` when the
first chain holds the object. -/
theorem chainProductChain_step_eq {A A₁ B B₁ R₁ : D'} {P₀ Q₀ R : D} (x : A ⟶ A₁) (x₂ : A₁ ⟶ R₁)
    (y : B ⟶ B₁) (y₂ : B₁ ⟶ 𝟙_ D') (c : R₁ ⟶ G.obj R) (a : A ⟶ G.obj P₀) (b : B ⟶ G.obj Q₀)
    (u : P₀ ⟶ R) (v : Q₀ ⟶ 𝟙_ D) (hx : x ≫ x₂ ≫ c = a ≫ G.map u)
    (hy : y ≫ y₂ = b ≫ G.map v ≫ η G) :
    (x ⊗ₘ y) ≫ ((x₂ ⊗ₘ y₂) ≫ (ρ_ R₁).hom) ≫ c =
      ((a ⊗ₘ b) ≫ μ G P₀ Q₀) ≫ G.map ((u ⊗ₘ v) ≫ (ρ_ R).hom) := by
  rw [Category.assoc, ← rightUnitor_naturality, ← Category.assoc (x₂ ⊗ₘ y₂),
    ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    Category.assoc, hx, hy]
  simp only [Functor.map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_assoc, μ_map_rightUnitor]
  simp only [tensorHom_def, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    whisker_exchange_assoc]

end UnitorLemmas

section TransferSquare

variable {E : Type u} [Category.{v} E] {D : Type u'} [Category.{v'} D] (G : E ⥤ D)

/-- The square that makes a comparison natural at a transfer, from the two squares that
compare the chain isomorphisms at its source and at its target. -/
theorem transfer_square {X₀ X₁ Y Y' Z₀ Z₁ : D} {Pₛ Pₜ R R' : E}
    (mₛ : X₀ ⟶ X₁) (cₛ' : X₁ ⟶ Y) (sh' : Y ⟶ Y') (cₜ' : Z₁ ≅ Y') (mₜ : Z₀ ≅ Z₁)
    (kₛ : X₀ ⟶ G.obj Pₛ) (kₜ : Z₀ ⟶ G.obj Pₜ) (lₛ : Y ⟶ G.obj R) (lₜ : Y' ≅ G.obj R')
    (cₛ : Pₛ ⟶ R) (cₜ : Pₜ ≅ R') (sh : R ⟶ R')
    (Ks : mₛ ≫ cₛ' ≫ lₛ = kₛ ≫ G.map cₛ) (Kt : mₜ.hom ≫ cₜ'.hom ≫ lₜ.hom = kₜ ≫ G.map cₜ.hom)
    (hsh : sh' = lₛ ≫ G.map sh ≫ lₜ.inv) :
    (mₛ ≫ (cₛ' ≫ sh' ≫ cₜ'.inv) ≫ mₜ.inv) ≫ kₜ = kₛ ≫ G.map (cₛ ≫ sh ≫ cₜ.inv) := by
  have Kt' : mₜ.inv ≫ kₜ = cₜ'.hom ≫ lₜ.hom ≫ G.map cₜ.inv := by
    rw [← cancel_epi mₜ.hom, Iso.hom_inv_id_assoc, reassoc_of% Kt, ← G.map_comp, Iso.hom_inv_id,
      G.map_id, Category.comp_id]
  subst hsh
  simp only [Category.assoc, Kt', Iso.inv_hom_id_assoc, G.map_comp]
  rw [reassoc_of% Ks]

end TransferSquare

section ChainProductTransfer

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (n : Nat)

/-- On the chain `s`, `onChainMapIso` of the lifts is the lift of the identification
$P_{[s = s]} = P$. -/
theorem onChainMapIso_lift_self (s : I) (P : C s) :
    (FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom s ≫
        eqToHom (onChain_self s ((liftFunctor (C s) n).obj P)) =
      (liftFunctor (C s) n).map (eqToHom (onChain_self s P)) := by
  simp [FreeTapedCategory.onChainMapIso]

/-- On a chain `k` other than `s`, `onChainMapIso` of the lifts removes the lift of the unit
through the unit isomorphism of the lift. -/
theorem onChainMapIso_lift_ne (s k : I) (P : C s) (h : k ≠ s) :
    (FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom k ≫
        eqToHom (onChain_of_ne ((liftFunctor (C s) n).obj P) h) =
      (liftFunctor (C k) n).map (eqToHom (onChain_of_ne P h)) ≫ η (liftFunctor (C k) n) := by
  simp [FreeTapedCategory.onChainMapIso, h]

/-- On a chain `k` other than `s`, `liftComparison` commutes with removing the unit. -/
theorem liftComparison_chain_ne (s k : I) (P : C s) (h : k ≠ s) :
    (F k).map ((FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom k) ≫
        (F k).map (eqToHom (onChain_of_ne ((liftFunctor (C s) n).obj P) h)) ≫ η (F k) =
      (liftComparison (F k) n).hom.app (onChain s P k) ≫
        (liftFunctor D n).map ((F k).map (eqToHom (onChain_of_ne P h)) ≫ η (F k)) ≫
          η (liftFunctor D n) := by
  have hn := (liftComparison (F k) n).hom.naturality (eqToHom (onChain_of_ne P h))
  simp only [Functor.comp_map] at hn
  rw [← (F k).map_comp_assoc, onChainMapIso_lift_ne n s k P h, (F k).map_comp_assoc,
    liftComparison_η,
    reassoc_of% hn, Functor.map_comp_assoc]

omit [BraidedCategory D] in
/-- On the chain `s`, `liftComparison` commutes with the identification
$P_{[s = s]} = P$. -/
theorem liftComparison_chain_self (s : I) (P : C s) :
    (F s).map ((FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom s) ≫
        (F s).map (eqToHom (onChain_self s ((liftFunctor (C s) n).obj P))) ≫
          (liftComparison (F s) n).hom.app P =
      (liftComparison (F s) n).hom.app (onChain s P s) ≫
        (liftFunctor D n).map ((F s).map (eqToHom (onChain_self s P))) := by
  have hn := (liftComparison (F s) n).hom.naturality (eqToHom (onChain_self s P))
  simp only [Functor.comp_map] at hn
  rw [← (F s).map_comp_assoc, onChainMapIso_lift_self, hn]

/-- When `s` is not in the list, `chainProductLiftIso` commutes with removing the units of
every chain, $\prod_i F_i([\mathbf{1}; n]) \cong \mathbf{1}$. -/
theorem chainProduct_map_onChainMapIso_unit : ∀ (i : I) (l : List I) (s : I) (P : C s)
    (hs : s ∉ i :: l),
    (chainProduct F i l).map
        (FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom ≫
        (chainProductUnitIso F i l s ((liftFunctor (C s) n).obj P) hs).hom =
      (chainProductLiftIso F n i l).hom.app (onChain s P) ≫
        (liftFunctor D n).map (chainProductUnitIso F i l s P hs).hom ≫ η (liftFunctor D n)
  | i, [], s, P, hs => by
      simp only [chainProductUnitIso, chainProduct_nil_map, chainProductLiftIso_nil_hom_app]
      exact liftComparison_chain_ne F n s i P
        (by rintro rfl; exact hs (List.mem_singleton_self _))
  | i, j :: l, s, P, hs => by
      have ih := chainProduct_map_onChainMapIso_unit j l s P
        (fun h => hs (List.mem_cons_of_mem i h))
      simp only [chainProductUnitIso, chainProduct_map_cons, chainProductLiftIso_cons_hom_app]
      exact chainProductUnit_step (liftFunctor D n) _ _ _ _ _ _ _ _
        (liftComparison_chain_ne F n s i P
          (by rintro rfl; exact hs List.mem_cons_self)) ih

/-- When `s` appears once in the list, `chainProductLiftIso` commutes with
`chainProductChainIso`, which removes the units of the other chains: the square that
`glueInnerBroadcast_transfer` needs at the source and at the target of a transfer. -/
theorem chainProduct_map_onChainMapIso_chain : ∀ (i : I) (l : List I) (s : I) (P : C s)
    (hs : s ∈ i :: l) (hnd : (i :: l).Nodup),
    (chainProduct F i l).map
        (FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) s P).hom ≫
        (chainProductChainIso F i l s ((liftFunctor (C s) n).obj P) hs hnd).hom ≫
        (liftComparison (F s) n).hom.app P =
      (chainProductLiftIso F n i l).hom.app (onChain s P) ≫
        (liftFunctor D n).map (chainProductChainIso F i l s P hs hnd).hom
  | i, [], s, P, hs, hnd => by
      obtain rfl := List.mem_singleton.mp hs
      simp only [chainProductChainIso, chainProduct_nil_map, chainProductLiftIso_nil_hom_app,
        Functor.mapIso_hom]
      exact liftComparison_chain_self F n s P
  | i, j :: l, s, P, hs, hnd => by
      by_cases h : s = i
      · subst h
        simp only [chainProductChainIso, dite_eq_left, chainProduct_map_cons,
          chainProductLiftIso_cons_hom_app]
        exact chainProductChain_step_eq (liftFunctor D n) _ _ _ _ _ _ _ _ _
          (liftComparison_chain_self F n s P)
          (chainProduct_map_onChainMapIso_unit F n j l s P (List.nodup_cons.mp hnd).1)
      · have ih := chainProduct_map_onChainMapIso_chain j l s P
          ((List.mem_cons.mp hs).resolve_left h) (List.nodup_cons.mp hnd).2
        simp only [chainProductChainIso, dite_eq_right h, chainProduct_map_cons,
          chainProductLiftIso_cons_hom_app]
        exact chainProductChain_step_ne (liftFunctor D n) _ _ _ _ _ _ _ _ _
          (liftComparison_chain_ne F n s i P (Ne.symm h)) ih

end ChainProductTransfer

end LeanNCD
