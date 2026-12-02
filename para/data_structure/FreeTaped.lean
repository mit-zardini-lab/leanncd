/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The free construction of taped categories

`FreeDirectedTapedCategory C Transfer` is the free construction behind every taped category
of *Models are Morphisms*: the taped category (the paper,
Definition "Taped Category"), the heterogeneous taped category
(the paper) and the multidirectional heterogeneous taped category
(the appendix "The Multidirectional Heterogeneous Taped Category" of
the paper). the diagram library's counterpart is
`para/data_structure/MultiCategory.py`, which holds one expression per chain.

A chain `i : I` holds expressions of a monoidal category `C i`. An object is an `I`-family
of objects, one on each chain. A morphism is generated from base morphisms, which are
families of morphisms, and from transfers. The transfers from the family `X` to the family
`Y` form the type `Transfer X Y`, which is a parameter of the construction. The morphisms
are closed under composition and the monoidal product, and are quotiented by the laws of a
monoidal category whose associators and unitors are the base morphisms of the associators
and unitors of the chains.

The main result is the lift principle, `FreeDirectedTapedCategory.lift` with
`FreeDirectedTapedCategory.lift_monoidal` and `FreeDirectedTapedCategory.functor_ext`.
`FreeTapedCategory C link` of `para/data_structure/Taped.lean` is the case of the
construction whose transfers have the type `onChain s P ⟶ onChain t Q`.
`MultidirectionalTaped S` of `para/data_structure/MultidirectionalTaped.lean` is the case
whose transfers place the object of a reverse chain on the other side of the transfer.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe z w v u v' u'

namespace FreeTapedCategory

section MonoidalFunctorLemmas

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable {E : Type*} [Category E] [MonoidalCategory E] (B : E ⥤ D) [B.Monoidal]

/-- The image of the associator under a strong monoidal functor is natural in morphisms
between images of objects. -/
theorem monoidalFunctor_associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : E}
    (a : B.obj X₁ ⟶ B.obj Y₁) (b : B.obj X₂ ⟶ B.obj Y₂) (c : B.obj X₃ ⟶ B.obj Y₃) :
    (δ B _ _ ≫ ((δ B _ _ ≫ (a ⊗ₘ b) ≫ μ B _ _) ⊗ₘ c) ≫ μ B _ _) ≫ B.map (α_ Y₁ Y₂ Y₃).hom =
      B.map (α_ X₁ X₂ X₃).hom ≫ (δ B _ _ ≫ (a ⊗ₘ (δ B _ _ ≫ (b ⊗ₘ c) ≫ μ B _ _)) ≫
        μ B _ _) := by
  rw [Functor.Monoidal.map_associator, Functor.Monoidal.map_associator]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  congr 1
  simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc (μ B Y₁ Y₂) c, Functor.Monoidal.whiskerRight_μ_δ_assoc,
    whisker_exchange_assoc a (μ B X₂ X₃), Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  simp

/-- The image of the left unitor under a strong monoidal functor is natural in morphisms
between images of objects. -/
theorem monoidalFunctor_leftUnitor_naturality {X Y : E} (a : B.obj X ⟶ B.obj Y) :
    (δ B _ _ ≫ (B.map (𝟙 (𝟙_ E)) ⊗ₘ a) ≫ μ B _ _) ≫ B.map (λ_ Y).hom =
      B.map (λ_ X).hom ≫ a := by
  rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor]
  simp only [Functor.map_id, id_tensorHom, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [whisker_exchange_assoc, id_whiskerLeft]
  simp

/-- The image of the right unitor under a strong monoidal functor is natural in morphisms
between images of objects. -/
theorem monoidalFunctor_rightUnitor_naturality {X Y : E} (a : B.obj X ⟶ B.obj Y) :
    (δ B _ _ ≫ (a ⊗ₘ B.map (𝟙 (𝟙_ E))) ≫ μ B _ _) ≫ B.map (ρ_ Y).hom =
      B.map (ρ_ X).hom ≫ a := by
  rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor]
  simp only [Functor.map_id, tensorHom_id, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← whisker_exchange_assoc, whiskerRight_id]
  simp

end MonoidalFunctorLemmas

end FreeTapedCategory

section Free

variable {I : Type w} {C : I → Type u}

/-- The objects of the free taped category whose transfers are given by `Transfer`, an
`I`-family of objects written $\boxtimes_{i \in I} X_i$ in the paper. `Transfer X Y` is the
type of transfers from the family `X` to the family `Y`. the diagram library's counterpart is the
`ProdObject` of `ProdObject`s that `MultiCategory.dom` returns. -/
@[ext]
structure FreeDirectedTapedCategory (C : I → Type u)
    (Transfer : (∀ i, C i) → (∀ i, C i) → Type z) where
  /-- The object on each chain. -/
  chains : ∀ i, C i

namespace FreeDirectedTapedCategory

variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {Transfer : (∀ i, C i) → (∀ i, C i) → Type z}

/-- The taped expressions before the quotient. `base f` is the base morphism
$\boxtimes_{i \in I} f_i$ of the family `f`. `transfer τ` is the transfer `τ`. `comp` and
`tensor` are composition and the chainwise monoidal product. -/
inductive Expression :
    FreeDirectedTapedCategory C Transfer → FreeDirectedTapedCategory C Transfer →
      Type (max w u v z)
  | base {X Y : ∀ i, C i} (f : X ⟶ Y) : Expression ⟨X⟩ ⟨Y⟩
  | transfer {X Y : ∀ i, C i} (τ : Transfer X Y) : Expression ⟨X⟩ ⟨Y⟩
  | comp {X Y Z : FreeDirectedTapedCategory C Transfer} (f : Expression X Y)
      (g : Expression Y Z) : Expression X Z
  | tensor {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (f : Expression X Y)
      (g : Expression X' Y') : Expression ⟨X.chains ⊗ X'.chains⟩ ⟨Y.chains ⊗ Y'.chains⟩

open Expression

/-- The relations of the free taped category: the laws of a category, the functoriality of
`base`, the bifunctoriality of the product, and the naturality of the associators and
unitors. The paper's sliding of transfers is a consequence, proved as
`FreeTapedCategory.transfer_sliding`. -/
inductive HomEquiv :
    ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Expression X Y → Expression X Y → Prop
  | refl {X Y} (f : Expression X Y) : HomEquiv f f
  | symm {X Y} {f g : Expression X Y} : HomEquiv f g → HomEquiv g f
  | trans {X Y} {f g h : Expression X Y} : HomEquiv f g → HomEquiv g h → HomEquiv f h
  | comp {X Y Z} {f f' : Expression X Y} {g g' : Expression Y Z} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.comp g) (f'.comp g')
  | tensor {X Y X' Y'} {f f' : Expression X Y} {g g' : Expression X' Y'} :
      HomEquiv f f' → HomEquiv g g' → HomEquiv (f.tensor g) (f'.tensor g')
  | id_comp {X Y} (f : Expression X Y) : HomEquiv ((base (𝟙 X.chains)).comp f) f
  | comp_id {X Y} (f : Expression X Y) : HomEquiv (f.comp (base (𝟙 Y.chains))) f
  | assoc {W X Y Z} (f : Expression W X) (g : Expression X Y) (h : Expression Y Z) :
      HomEquiv ((f.comp g).comp h) (f.comp (g.comp h))
  | base_comp {X Y Z : ∀ i, C i} (f : X ⟶ Y) (g : Y ⟶ Z) :
      HomEquiv (base (Transfer := Transfer) (f ≫ g)) ((base f).comp (base g))
  | base_tensor {X Y X' Y' : ∀ i, C i} (f : X ⟶ Y) (g : X' ⟶ Y') :
      HomEquiv (base (Transfer := Transfer) (f ⊗ₘ g)) ((base f).tensor (base g))
  | tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂} (f₁ : Expression X₁ Y₁) (g₁ : Expression Y₁ Z₁)
      (f₂ : Expression X₂ Y₂) (g₂ : Expression Y₂ Z₂) :
      HomEquiv ((f₁.comp g₁).tensor (f₂.comp g₂)) ((f₁.tensor f₂).comp (g₁.tensor g₂))
  | associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} (f₁ : Expression X₁ Y₁)
      (f₂ : Expression X₂ Y₂) (f₃ : Expression X₃ Y₃) :
      HomEquiv (((f₁.tensor f₂).tensor f₃).comp
          (base (α_ Y₁.chains Y₂.chains Y₃.chains).hom))
        ((base (α_ X₁.chains X₂.chains X₃.chains).hom).comp (f₁.tensor (f₂.tensor f₃)))
  | leftUnitor_naturality {X Y} (f : Expression X Y) :
      HomEquiv (((base (𝟙 (𝟙_ (∀ i, C i)))).tensor f).comp (base (λ_ Y.chains).hom))
        ((base (λ_ X.chains).hom).comp f)
  | rightUnitor_naturality {X Y} (f : Expression X Y) :
      HomEquiv ((f.tensor (base (𝟙 (𝟙_ (∀ i, C i))))).comp (base (ρ_ Y.chains).hom))
        ((base (ρ_ X.chains).hom).comp f)

/-- `HomEquiv` as a setoid on the expressions between two objects. -/
instance setoidHom (X Y : FreeDirectedTapedCategory C Transfer) : Setoid (Expression X Y) :=
  ⟨HomEquiv, ⟨HomEquiv.refl, HomEquiv.symm, HomEquiv.trans⟩⟩

/-- The free construction is a category, with the identity the base morphism of the
identity family. -/
instance category : Category.{max w u v z} (FreeDirectedTapedCategory C Transfer) where
  Hom X Y := Quotient (setoidHom X Y)
  id X := ⟦base (𝟙 X.chains)⟧
  comp := Quotient.map₂ Expression.comp (fun _ _ hf _ _ hg => HomEquiv.comp hf hg)
  id_comp := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (HomEquiv.id_comp f)
  comp_id := by
    rintro X Y ⟨f⟩
    exact Quotient.sound (HomEquiv.comp_id f)
  assoc := by
    rintro W X Y Z ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (HomEquiv.assoc f g h)

/-- The class of an expression. -/
def homOf {X Y : FreeDirectedTapedCategory C Transfer} (f : Expression X Y) : X ⟶ Y := ⟦f⟧

/-- The class of a composite expression is the composite of the classes. -/
theorem homOf_comp {X Y Z : FreeDirectedTapedCategory C Transfer} (f : Expression X Y)
    (g : Expression Y Z) : homOf (f.comp g) = homOf f ≫ homOf g := rfl

/-- The base morphism $\boxtimes_{i \in I} f_i$ of a family of morphisms. -/
def baseHom {X Y : FreeDirectedTapedCategory C Transfer} (f : X.chains ⟶ Y.chains) :
    X ⟶ Y :=
  homOf (Expression.base f)

theorem id_eq_baseHom (X : FreeDirectedTapedCategory C Transfer) :
    𝟙 X = baseHom (𝟙 X.chains) := rfl

/-- The base morphism of a composite family is the composite of the base morphisms. -/
theorem baseHom_comp {X Y Z : FreeDirectedTapedCategory C Transfer} (f : X.chains ⟶ Y.chains)
    (g : Y.chains ⟶ Z.chains) : baseHom (f ≫ g) = (baseHom f ≫ baseHom g : X ⟶ Z) :=
  Quotient.sound (HomEquiv.base_comp f g)

@[simp]
theorem baseHom_id (X : FreeDirectedTapedCategory C Transfer) :
    baseHom (𝟙 X.chains) = 𝟙 X := rfl

/-- The functor that sends a family of morphisms to its base morphism. -/
@[simps obj]
def base : (∀ i, C i) ⥤ FreeDirectedTapedCategory C Transfer where
  obj X := ⟨X⟩
  map f := baseHom f
  map_id _ := rfl
  map_comp f g := baseHom_comp f g

@[simp]
theorem base_map {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (base (Transfer := Transfer)).map f = baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f := rfl

/-- The morphism of a transfer `τ : Transfer X Y`. -/
def transfer {X Y : ∀ i, C i} (τ : Transfer X Y) :
    (⟨X⟩ : FreeDirectedTapedCategory C Transfer) ⟶ ⟨Y⟩ :=
  homOf (Expression.transfer τ)

section Monoidal

/-- The chainwise monoidal product of two morphisms. -/
def tensorHom {X Y X' Y' : FreeDirectedTapedCategory C Transfer} :
    (X ⟶ Y) → (X' ⟶ Y') →
      ((⟨X.chains ⊗ X'.chains⟩ : FreeDirectedTapedCategory C Transfer) ⟶
        ⟨Y.chains ⊗ Y'.chains⟩) :=
  Quotient.map₂ Expression.tensor (fun _ _ hf _ _ hg => HomEquiv.tensor hf hg)

/-- The isomorphism given by an isomorphism of families. -/
def baseIso {X Y : FreeDirectedTapedCategory C Transfer} (e : X.chains ≅ Y.chains) :
    X ≅ Y where
  hom := baseHom e.hom
  inv := baseHom e.inv
  hom_inv_id := by rw [← baseHom_comp, e.hom_inv_id, baseHom_id]
  inv_hom_id := by rw [← baseHom_comp, e.inv_hom_id, baseHom_id]

/-- The chainwise monoidal structure, with the associators and unitors the base morphisms
of those of the chains. On a reverse chain the product is that of the opposite category,
which keeps its order. -/
instance monoidalCategoryStruct :
    MonoidalCategoryStruct (FreeDirectedTapedCategory C Transfer) where
  tensorObj X Y := ⟨X.chains ⊗ Y.chains⟩
  tensorHom := tensorHom
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorUnit := ⟨𝟙_ (∀ i, C i)⟩
  associator X Y Z := baseIso (α_ X.chains Y.chains Z.chains)
  leftUnitor X := baseIso (λ_ X.chains)
  rightUnitor X := baseIso (ρ_ X.chains)

@[simp]
theorem tensorObj_chains (X Y : FreeDirectedTapedCategory C Transfer) :
    (X ⊗ Y).chains = X.chains ⊗ Y.chains := rfl

@[simp]
theorem tensorUnit_chains :
    (𝟙_ (FreeDirectedTapedCategory C Transfer)).chains = 𝟙_ (∀ i, C i) := rfl

theorem associator_hom_eq (X Y Z : FreeDirectedTapedCategory C Transfer) :
    (α_ X Y Z).hom = baseHom (α_ X.chains Y.chains Z.chains).hom := rfl

theorem leftUnitor_hom_eq (X : FreeDirectedTapedCategory C Transfer) :
    (λ_ X).hom = baseHom (λ_ X.chains).hom := rfl

theorem rightUnitor_hom_eq (X : FreeDirectedTapedCategory C Transfer) :
    (ρ_ X).hom = baseHom (ρ_ X.chains).hom := rfl

/-- The base morphism of a product of families is the product of the base morphisms. -/
theorem baseHom_tensor {X Y X' Y' : FreeDirectedTapedCategory C Transfer}
    (f : X.chains ⟶ Y.chains) (g : X'.chains ⟶ Y'.chains) :
    baseHom (X := X ⊗ X') (Y := Y ⊗ Y') (f ⊗ₘ g) = (baseHom f ⊗ₘ baseHom g) :=
  Quotient.sound (HomEquiv.base_tensor f g)

/-- The free construction is a monoidal category. -/
instance monoidalCategory : MonoidalCategory (FreeDirectedTapedCategory C Transfer) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => by
      rw [id_eq_baseHom, id_eq_baseHom, ← baseHom_tensor, id_tensorHom_id]
      rfl)
    (tensorHom_comp_tensorHom := by
      rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
      exact Quotient.sound (HomEquiv.symm (HomEquiv.tensor_comp f₁ g₁ f₂ g₂)))
    (associator_naturality := by
      rintro _ _ _ _ _ _ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
      exact Quotient.sound (HomEquiv.associator_naturality f₁ f₂ f₃))
    (leftUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact Quotient.sound (HomEquiv.leftUnitor_naturality f))
    (rightUnitor_naturality := by
      rintro _ _ ⟨f⟩
      exact Quotient.sound (HomEquiv.rightUnitor_naturality f))
    (pentagon := fun W X Y Z => by
      simp only [associator_hom_eq, id_eq_baseHom, ← baseHom_tensor, ← baseHom_comp]
      congr 1
      simp only [tensorHom_id, id_tensorHom]
      exact MonoidalCategory.pentagon W.chains X.chains Y.chains Z.chains)
    (triangle := fun X Y => by
      simp only [associator_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, id_eq_baseHom,
        ← baseHom_tensor, ← baseHom_comp]
      congr 1
      simp only [tensorHom_id, id_tensorHom]
      exact MonoidalCategory.triangle X.chains Y.chains)

@[simp]
theorem baseHom_whiskerRight {X Y : FreeDirectedTapedCategory C Transfer}
    (f : X.chains ⟶ Y.chains) (Z : FreeDirectedTapedCategory C Transfer) :
    baseHom (X := X ⊗ Z) (Y := Y ⊗ Z) (f ▷ Z.chains) = baseHom f ▷ Z := by
  rw [← tensorHom_id, baseHom_tensor, ← tensorHom_id]
  rfl

@[simp]
theorem baseHom_whiskerLeft (X : FreeDirectedTapedCategory C Transfer)
    {Y Z : FreeDirectedTapedCategory C Transfer} (f : Y.chains ⟶ Z.chains) :
    baseHom (X := X ⊗ Y) (Y := X ⊗ Z) (X.chains ◁ f) = X ◁ baseHom f := by
  rw [← id_tensorHom, baseHom_tensor, ← id_tensorHom]
  rfl

/-- `base` is a strict monoidal functor. -/
instance base_monoidal : (base (C := C) (Transfer := Transfer)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' =>
        (Category.comp_id _).trans ((baseHom_whiskerRight (X := ⟨_⟩) (Y := ⟨_⟩) f
          ⟨X'⟩).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X' f =>
        (Category.comp_id _).trans ((baseHom_whiskerLeft ⟨X'⟩ (Y := ⟨_⟩) (Z := ⟨_⟩)
          f).symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
        rfl
      left_unitality := fun X => by
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X => by
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

end Monoidal

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (B : (∀ i, C i) ⥤ D) [B.Monoidal]
variable (τ : ∀ {X Y : ∀ i, C i}, Transfer X Y → (B.obj X ⟶ B.obj Y))

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The image of an expression under the functor determined by `B` and `τ`. -/
def liftExpression : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Expression X Y →
    (B.obj X.chains ⟶ B.obj Y.chains)
  | _, _, .base f => B.map f
  | _, _, .transfer t => τ t
  | _, _, .comp f g => liftExpression f ≫ liftExpression g
  | _, _, .tensor f g => δ B _ _ ≫ (liftExpression f ⊗ₘ liftExpression g) ≫ μ B _ _

/-- Related expressions have the same image, since every relation is a law of monoidal
categories that a strong monoidal functor preserves. -/
theorem liftExpression_sound {X Y : FreeDirectedTapedCategory C Transfer}
    {f g : Expression X Y} (hfg : HomEquiv f g) :
    liftExpression B τ f = liftExpression B τ g := by
  induction hfg with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [liftExpression, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [liftExpression, ih₁, ih₂]
  | id_comp => simp [liftExpression]
  | comp_id => simp [liftExpression]
  | assoc => simp [liftExpression]
  | base_comp => simp [liftExpression]
  | base_tensor f g => exact Functor.Monoidal.map_tensor B f g
  | tensor_comp => simp [liftExpression]
  | associator_naturality f₁ f₂ f₃ =>
      exact FreeTapedCategory.monoidalFunctor_associator_naturality B _ _ _
  | leftUnitor_naturality f => exact FreeTapedCategory.monoidalFunctor_leftUnitor_naturality B _
  | rightUnitor_naturality f =>
      exact FreeTapedCategory.monoidalFunctor_rightUnitor_naturality B _

/-- The lift principle of the free taped category. A strong monoidal functor `B` out of the
chainwise product category, which fixes the images of objects and of base morphisms, and a
choice `τ` of image for each transfer, determine a functor out of the free taped category.
No condition on `τ` is needed, since every relation of the free taped category is a law of
monoidal categories. The cut of the paper takes `B` to be the evaluation at a chain, and the
glue takes `B` to be the monoidal product of the chains. -/
def lift : FreeDirectedTapedCategory C Transfer ⥤ D where
  obj X := B.obj X.chains
  map := Quotient.lift (liftExpression B τ) (fun _ _ h => liftExpression_sound B τ h)
  map_id _ := B.map_id _
  map_comp := by
    rintro _ _ _ ⟨f⟩ ⟨g⟩
    rfl

@[simp]
theorem lift_obj (X : FreeDirectedTapedCategory C Transfer) :
    (lift B τ).obj X = B.obj X.chains := rfl

@[simp]
theorem lift_map_baseHom {X Y : FreeDirectedTapedCategory C Transfer}
    (f : X.chains ⟶ Y.chains) : (lift B τ).map (baseHom f) = B.map f := rfl

@[simp]
theorem lift_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (lift B τ).map (base.map f : (⟨X⟩ : FreeDirectedTapedCategory C Transfer) ⟶ ⟨Y⟩) =
      B.map f := rfl

@[simp]
theorem lift_map_transfer {X Y : ∀ i, C i} (t : Transfer X Y) :
    (lift B τ).map (transfer t) = τ t := rfl

/-- The lift sends a product of morphisms to the product of the images, conjugated by the
structure isomorphisms of `B`. -/
theorem lift_map_tensorHom {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (lift B τ).map (f ⊗ₘ g) =
      δ B _ _ ≫ ((lift B τ).map f ⊗ₘ (lift B τ).map g) ≫ μ B _ _ := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- The functor given by the lift principle is strong monoidal, with the structure
isomorphisms of `B`. -/
instance lift_monoidal : (lift (Transfer := Transfer) B τ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso B
      μIso := fun X Y => Functor.Monoidal.μIso B X.chains Y.chains
      μIso_hom_natural_left := fun f X' => by
        change _ = _ ≫ (lift B τ).map (f ⊗ₘ 𝟙 X')
        rw [lift_map_tensorHom, Functor.map_id]
        erw [Functor.Monoidal.μ_δ_assoc, tensorHom_id]
        rfl
      μIso_hom_natural_right := fun X' f => by
        change _ = _ ≫ (lift B τ).map (𝟙 X' ⊗ₘ f)
        rw [lift_map_tensorHom, Functor.map_id]
        erw [Functor.Monoidal.μ_δ_assoc, id_tensorHom]
        rfl
      associativity := fun X Y Z => by
        simp only [Functor.Monoidal.μIso_hom]
        exact Functor.LaxMonoidal.associativity B X.chains Y.chains Z.chains
      left_unitality := fun X => by
        simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.εIso_hom]
        exact Functor.LaxMonoidal.left_unitality B X.chains
      right_unitality := fun X => by
        simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.εIso_hom]
        exact Functor.LaxMonoidal.right_unitality B X.chains }

omit [MonoidalCategory D] in
/-- Two functors out of the free taped category are equal when they agree on objects, on
base morphisms, on transfers, and on products of morphisms. -/
theorem functor_ext {F G : FreeDirectedTapedCategory C Transfer ⥤ D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hbase : ∀ {X Y : ∀ i, C i} (f : X ⟶ Y),
      F.map (base.map f : (⟨X⟩ : FreeDirectedTapedCategory C Transfer) ⟶ ⟨Y⟩) =
        eqToHom (hobj _) ≫ G.map (base.map f) ≫ eqToHom (hobj _).symm)
    (htransfer : ∀ {X Y : ∀ i, C i} (t : Transfer X Y),
      F.map (transfer t) = eqToHom (hobj _) ≫ G.map (transfer t) ≫ eqToHom (hobj _).symm)
    (htensor : ∀ {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y)
      (g : X' ⟶ Y'),
      F.map f = eqToHom (hobj _) ≫ G.map f ≫ eqToHom (hobj _).symm →
      F.map g = eqToHom (hobj _) ≫ G.map g ≫ eqToHom (hobj _).symm →
      F.map (f ⊗ₘ g) = eqToHom (hobj _) ≫ G.map (f ⊗ₘ g) ≫ eqToHom (hobj _).symm) :
    F = G := by
  refine Functor.ext hobj ?_
  intro X Y f
  induction f using Quotient.inductionOn with
  | h e =>
    induction e with
    | base f => exact hbase f
    | transfer t => exact htransfer t
    | comp f g ihf ihg =>
        change F.map (homOf f ≫ homOf g) = eqToHom _ ≫ G.map (homOf f ≫ homOf g) ≫ eqToHom _
        rw [F.map_comp, G.map_comp]
        erw [ihf, ihg]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rfl
    | tensor f g ihf ihg => exact htensor (homOf f) (homOf g) ihf ihg

end Lift

end FreeDirectedTapedCategory

end Free

end LeanNCD
