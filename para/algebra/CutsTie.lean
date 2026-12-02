/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.Cut

/-!
# Tying the cuts gives the glue

the paper says that the chains of a taped expression "can be cut into
grab-drop expressions, and glued into a single hypergraph, by tying the shared slots".
`para/algebra/Cut.lean` states the claim as `CutsTieConjecture` for two chains of a
symmetric monoidal category that pass values one way, from the chain `0` to the chain `1`,
and proves it for the generators. This file proves it for every expression, as `cutsTie`,
so the conjecture is a theorem. The reindexing that matches the drop tape of the first cut
to the grab tape of the second is chosen existentially. When two slots share a name, the
theorem says that some matching of the slots by name gives the glue.

The proof goes by induction on taped expressions. A product $f \otimes g$ is written as
$(f \otimes \mathrm{id}) ; (\mathrm{id} \otimes g)$, so the cases are a base morphism, a
transfer, a composite, and a whiskering on either side. In each case the tie of the cuts is
`tieCore` of two morphisms of `C`: `tieLeft`, the cut on the chain `0` with its grab tape
filled by the unit and its drop tape reindexed to the grab tape of the chain `1`, and
`tieRight`, the cut on the chain `1` with its drop tape discarded into the unit.
`tieCore_comp`, `tieCore_whiskerRight` and `tieCore_whiskerLeft` are the three equations of
string diagrams that the cases need. The last one uses the symmetry of `C`, since
`GBTriplet.whiskerLeft` carries the grab tape past the whiskering object with the braiding.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tie of a morphism $f_0 : X_0 \to Y_0 \otimes T$ of the chain `0` and a morphism
$f_1 : T \otimes X_1 \to Y_1$ of the chain `1` along the wire `T`, the morphism
$(f_0 \otimes X_1) ; \alpha ; (Y_0 \otimes f_1) : X_0 \otimes X_1 \to Y_0 \otimes Y_1$. It is
`tieUnderlying` once the tapes of the cuts are filled, as `tieUnderlying_eq_tieCore` states. -/
def tieCore {X₀ Y₀ X₁ Y₁ T : C} (f₀ : X₀ ⟶ Y₀ ⊗ T) (f₁ : T ⊗ X₁ ⟶ Y₁) : X₀ ⊗ X₁ ⟶ Y₀ ⊗ Y₁ :=
  f₀ ▷ X₁ ≫ (α_ _ _ _).hom ≫ Y₀ ◁ f₁

/-- The underlying morphism $f : A \otimes X \to Y \otimes D$ of the cut on the chain `0`, with
its grab tape filled by $a : 1 \to A$ and its drop tape sent along $r : D \to T$. -/
def tieLeft {X Y A D T : C} (f : A ⊗ X ⟶ Y ⊗ D) (a : 𝟙_ C ⟶ A) (r : D ⟶ T) : X ⟶ Y ⊗ T :=
  (λ_ X).inv ≫ a ▷ X ≫ f ≫ Y ◁ r

/-- The underlying morphism $f : T \otimes X \to Y \otimes B$ of the cut on the chain `1`, with
its drop tape discarded along $b : B \to 1$. -/
def tieRight {X Y T B : C} (f : T ⊗ X ⟶ Y ⊗ B) (b : B ⟶ 𝟙_ C) : T ⊗ X ⟶ Y :=
  f ≫ Y ◁ b ≫ (ρ_ Y).hom

/-- The composite of two ties is one tie along the product $S \otimes T$ of their wires. The
first tie's chain-`1` morphism runs after the second tie's chain-`0` morphism, which acts on
another wire. -/
theorem tieCore_comp {X₀ Y₀ Z₀ X₁ Y₁ Z₁ T S : C} (f₀ : X₀ ⟶ Y₀ ⊗ T) (f₁ : T ⊗ X₁ ⟶ Y₁)
    (g₀ : Y₀ ⟶ Z₀ ⊗ S) (g₁ : S ⊗ Y₁ ⟶ Z₁) :
    tieCore f₀ f₁ ≫ tieCore g₀ g₁ =
      tieCore (f₀ ≫ g₀ ▷ T ≫ (α_ Z₀ S T).hom) ((α_ S T X₁).hom ≫ S ◁ f₁ ≫ g₁) := by
  simp only [tieCore]
  calc _ = f₀ ▷ X₁ ⊗≫ (Y₀ ◁ f₁ ≫ g₀ ▷ Y₁) ⊗≫ Z₀ ◁ g₁ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `tieLeft` of the composite triplet `GBTriplet.comp`, whose grab tape $R \otimes P$ is
filled by $\lambda^{-1} ; (a_g \otimes a_f)$ and whose drop tape $S \otimes Q$ is sent along
$r_g \otimes r_f$, is `tieLeft` of the first triplet followed by `tieLeft` of the second. -/
theorem tieLeft_comp {X Y Z Af Ag Df Dg Tf Tg : C} (f : Af ⊗ X ⟶ Y ⊗ Df)
    (g : Ag ⊗ Y ⟶ Z ⊗ Dg) (af : 𝟙_ C ⟶ Af) (ag : 𝟙_ C ⟶ Ag) (rf : Df ⟶ Tf) (rg : Dg ⟶ Tg) :
    tieLeft ((α_ _ _ _).hom ≫ Ag ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ Df ≫ (α_ _ _ _).hom)
        ((λ_ (𝟙_ C)).inv ≫ (ag ⊗ₘ af)) (rg ⊗ₘ rf) =
      tieLeft f af rf ≫ tieLeft g ag rg ▷ Tf ≫ (α_ _ _ _).hom := by
  simp only [tieLeft]
  calc _ = 𝟙 _ ⊗≫ (ag ▷ (𝟙_ C ⊗ X) ≫ Ag ◁ (af ▷ X ≫ f)) ⊗≫
        (g ▷ Df ≫ (Z ⊗ Dg) ◁ rf) ⊗≫ Z ◁ rg ▷ Tf ⊗≫ 𝟙 _ := by
          rw [tensorHom_def, tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (ag ▷ (𝟙_ C ⊗ X) ≫ Ag ◁ (af ▷ X ≫ f ≫ Y ◁ rf)) ⊗≫
        g ▷ Tf ⊗≫ Z ◁ rg ▷ Tf ⊗≫ 𝟙 _ := by rw [← whisker_exchange g rf]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `tieRight` of the composite triplet `GBTriplet.comp`, whose drop tape is discarded along
$(b_g \otimes b_f) ; \lambda$, is `tieRight` of the first triplet followed by `tieRight` of
the second. -/
theorem tieRight_comp {X Y Z Rf Rg Bf Bg : C} (f : Rf ⊗ X ⟶ Y ⊗ Bf)
    (g : Rg ⊗ Y ⟶ Z ⊗ Bg) (bf : Bf ⟶ 𝟙_ C) (bg : Bg ⟶ 𝟙_ C) :
    tieRight ((α_ _ _ _).hom ≫ Rg ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ Bf ≫ (α_ _ _ _).hom)
        ((bg ⊗ₘ bf) ≫ (λ_ (𝟙_ C)).hom) =
      (α_ _ _ _).hom ≫ Rg ◁ tieRight f bf ≫ tieRight g bg := by
  simp only [tieRight]
  calc _ = 𝟙 _ ⊗≫ Rg ◁ f ⊗≫ (g ▷ Bf ≫ (Z ⊗ Bg) ◁ bf) ⊗≫ Z ◁ bg ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          rw [tensorHom_def']; monoidal
    _ = _ := by rw [← whisker_exchange g bf]; monoidal

end Monoidal

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- `tieLeft` of `GBTriplet.whiskerRight t Z` is `tieLeft` of `t` beside `Z`, followed by the
braiding that carries the tape past `Z`. -/
theorem tieLeft_whiskerRight {X Y T : C} (t : GBTriplet X Y) (Z : C) (a : 𝟙_ C ⟶ t.grab.obj)
    (r : t.drop.obj ⟶ T) :
    tieLeft (t.whiskerRight Z).underlying a r =
      tieLeft t.underlying a r ▷ Z ≫ (α_ Y T Z).hom ≫ Y ◁ (β_ T Z).hom ≫ (α_ Y Z T).inv := by
  obtain ⟨A, D, f⟩ := t
  simp only [tieLeft, GBTriplet.whiskerRight]
  calc _ = 𝟙 _ ⊗≫ a ▷ X ▷ Z ⊗≫ f ▷ Z ⊗≫ Y ◁ ((β_ D.obj Z).hom ≫ Z ◁ r) ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by rw [← braiding_naturality_left]; monoidal

/-- `tieRight` of `GBTriplet.whiskerRight t Z` is `tieRight` of `t` beside `Z`. The braiding of
the drop tape past `Z` disappears when the tape is discarded into the unit. -/
theorem tieRight_whiskerRight {X Y : C} (t : GBTriplet X Y) (Z : C) (b : t.drop.obj ⟶ 𝟙_ C) :
    tieRight (t.whiskerRight Z).underlying b =
      (α_ t.grab.obj X Z).inv ≫ tieRight t.underlying b ▷ Z := by
  obtain ⟨A, D, f⟩ := t
  simp only [tieRight, GBTriplet.whiskerRight]
  calc _ = 𝟙 _ ⊗≫ f ▷ Z ⊗≫ Y ◁ ((β_ D.obj Z).hom ≫ Z ◁ b) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← braiding_naturality_left, braiding_tensorUnit_left]; monoidal

/-- `tieLeft` of `GBTriplet.whiskerLeft Z t` is `Z` beside `tieLeft` of `t`. The braiding of the
grab tape past `Z` disappears when the tape is filled from the unit. -/
theorem tieLeft_whiskerLeft {X Y T : C} (t : GBTriplet X Y) (Z : C) (a : 𝟙_ C ⟶ t.grab.obj)
    (r : t.drop.obj ⟶ T) :
    tieLeft (t.whiskerLeft Z).underlying a r = Z ◁ tieLeft t.underlying a r ≫ (α_ Z Y T).inv := by
  obtain ⟨A, D, f⟩ := t
  simp only [tieLeft, GBTriplet.whiskerLeft]
  calc _ = 𝟙 _ ⊗≫ (a ▷ Z ≫ (β_ A.obj Z).hom) ▷ X ⊗≫ Z ◁ f ⊗≫ Z ◁ Y ◁ r ⊗≫ 𝟙 _ := by
          monoidal
    _ = _ := by rw [braiding_naturality_left, braiding_tensorUnit_left]; monoidal

/-- `tieRight` of `GBTriplet.whiskerLeft Z t` is the braiding that carries the grab tape past
`Z`, followed by `Z` beside `tieRight` of `t`. -/
theorem tieRight_whiskerLeft {X Y : C} (t : GBTriplet X Y) (Z : C) (b : t.drop.obj ⟶ 𝟙_ C) :
    tieRight (t.whiskerLeft Z).underlying b =
      (α_ t.grab.obj Z X).inv ≫ (β_ t.grab.obj Z).hom ▷ X ≫ (α_ Z t.grab.obj X).hom ≫
        Z ◁ tieRight t.underlying b := by
  obtain ⟨A, D, f⟩ := t
  simp only [tieRight, GBTriplet.whiskerLeft]
  monoidal

/-- Carrying `T` past `Z₀` and then applying $f_1$ beside `Z₀` is carrying `X₁` back past
`Z₀`, applying $f_1$, and carrying its result past `Z₀`. -/
theorem tieCore_whiskerRight_aux {T X₁ Y₁ Z₀ : C} (f₁ : T ⊗ X₁ ⟶ Y₁) :
    (β_ T Z₀).hom ▷ X₁ ≫ (α_ Z₀ T X₁).hom ≫ Z₀ ◁ f₁ =
      (α_ T Z₀ X₁).hom ≫ T ◁ (β_ X₁ Z₀).inv ≫ (α_ T X₁ Z₀).inv ≫ f₁ ▷ Z₀ ≫
        (β_ Y₁ Z₀).hom := by
  rw [BraidedCategory.braiding_naturality_left, braiding_tensor_left_hom]
  simp

/-- The tie of two cuts whiskered on the right by `Z₀` and `Z₁` is the tie of the cuts beside
$Z_0 \otimes Z_1$, conjugated by the interleaving `tensorμ` that the glue uses for products. -/
theorem tieCore_whiskerRight {X₀ Y₀ X₁ Y₁ T Z₀ Z₁ : C} (f₀ : X₀ ⟶ Y₀ ⊗ T)
    (f₁ : T ⊗ X₁ ⟶ Y₁) :
    tieCore (f₀ ▷ Z₀ ≫ (α_ Y₀ T Z₀).hom ≫ Y₀ ◁ (β_ T Z₀).hom ≫ (α_ Y₀ Z₀ T).inv)
        ((α_ T X₁ Z₁).inv ≫ f₁ ▷ Z₁) =
      tensorδ X₀ X₁ Z₀ Z₁ ≫ tieCore f₀ f₁ ▷ (Z₀ ⊗ Z₁) ≫ tensorμ Y₀ Y₁ Z₀ Z₁ := by
  calc _ = f₀ ▷ Z₀ ▷ (X₁ ⊗ Z₁) ⊗≫
        Y₀ ◁ ((β_ T Z₀).hom ▷ X₁ ≫ (α_ Z₀ T X₁).hom ≫ Z₀ ◁ f₁) ▷ Z₁ ⊗≫ 𝟙 _ := by
          simp only [tieCore]; monoidal
    _ = f₀ ▷ Z₀ ▷ (X₁ ⊗ Z₁) ⊗≫
        Y₀ ◁ ((α_ T Z₀ X₁).hom ≫ T ◁ (β_ X₁ Z₀).inv ≫ (α_ T X₁ Z₀).inv ≫ f₁ ▷ Z₀ ≫
          (β_ Y₁ Z₀).hom) ▷ Z₁ ⊗≫ 𝟙 _ := by rw [tieCore_whiskerRight_aux]
    _ = 𝟙 _ ⊗≫ (f₀ ▷ ((Z₀ ⊗ X₁) ⊗ Z₁) ≫ (Y₀ ⊗ T) ◁ ((β_ X₁ Z₀).inv ▷ Z₁)) ⊗≫
        Y₀ ◁ f₁ ▷ Z₀ ▷ Z₁ ⊗≫ Y₀ ◁ (β_ Y₁ Z₀).hom ▷ Z₁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X₀ ◁ ((β_ X₁ Z₀).inv ▷ Z₁) ≫ f₀ ▷ ((X₁ ⊗ Z₀) ⊗ Z₁)) ⊗≫
        Y₀ ◁ f₁ ▷ Z₀ ▷ Z₁ ⊗≫ Y₀ ◁ (β_ Y₁ Z₀).hom ▷ Z₁ ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [tieCore, tensorδ, tensorμ]; monoidal

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Applying $f_0$ beside `Z₁` and carrying `T` past `Z₁` is carrying `X₀` past `Z₁`, applying
$f_0$, and carrying `Y₀` back past `Z₁`. The proof uses the symmetry of `C`. -/
theorem tieCore_whiskerLeft_aux {X₀ Y₀ T Z₁ : C} (f₀ : X₀ ⟶ Y₀ ⊗ T) :
    f₀ ▷ Z₁ ≫ (α_ Y₀ T Z₁).hom ≫ Y₀ ◁ (β_ T Z₁).hom =
      (β_ Z₁ X₀).inv ≫ Z₁ ◁ f₀ ≫ (α_ Z₁ Y₀ T).inv ≫ (β_ Z₁ Y₀).hom ▷ T ≫
        (α_ Y₀ Z₁ T).hom := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding,
    ← BraidedCategory.braiding_naturality_left_assoc, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
  simp

/-- The tie of two cuts whiskered on the left by `Z₀` and `Z₁` is $Z_0 \otimes Z_1$ beside the
tie of the cuts, conjugated by the interleaving `tensorμ` that the glue uses for products. -/
theorem tieCore_whiskerLeft {X₀ Y₀ X₁ Y₁ T Z₀ Z₁ : C} (f₀ : X₀ ⟶ Y₀ ⊗ T)
    (f₁ : T ⊗ X₁ ⟶ Y₁) :
    tieCore (Z₀ ◁ f₀ ≫ (α_ Z₀ Y₀ T).inv)
        ((α_ T Z₁ X₁).inv ≫ (β_ T Z₁).hom ▷ X₁ ≫ (α_ Z₁ T X₁).hom ≫ Z₁ ◁ f₁) =
      tensorδ Z₀ Z₁ X₀ X₁ ≫ (Z₀ ⊗ Z₁) ◁ tieCore f₀ f₁ ≫ tensorμ Z₀ Z₁ Y₀ Y₁ := by
  calc _ = 𝟙 _ ⊗≫ Z₀ ◁ (f₀ ▷ Z₁ ≫ (α_ Y₀ T Z₁).hom ≫ Y₀ ◁ (β_ T Z₁).hom) ▷ X₁ ⊗≫
        Z₀ ◁ Y₀ ◁ Z₁ ◁ f₁ ⊗≫ 𝟙 _ := by simp only [tieCore]; monoidal
    _ = 𝟙 _ ⊗≫ Z₀ ◁ ((β_ Z₁ X₀).inv ≫ Z₁ ◁ f₀ ≫ (α_ Z₁ Y₀ T).inv ≫ (β_ Z₁ Y₀).hom ▷ T ≫
        (α_ Y₀ Z₁ T).hom) ▷ X₁ ⊗≫ Z₀ ◁ Y₀ ◁ Z₁ ◁ f₁ ⊗≫ 𝟙 _ := by
          rw [tieCore_whiskerLeft_aux]
    _ = 𝟙 _ ⊗≫ Z₀ ◁ (β_ Z₁ X₀).inv ▷ X₁ ⊗≫ Z₀ ◁ Z₁ ◁ f₀ ▷ X₁ ⊗≫
        Z₀ ◁ ((β_ Z₁ Y₀).hom ▷ (T ⊗ X₁) ≫ (Y₀ ⊗ Z₁) ◁ f₁) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z₀ ◁ (β_ Z₁ X₀).inv ▷ X₁ ⊗≫ Z₀ ◁ Z₁ ◁ f₀ ▷ X₁ ⊗≫
        Z₀ ◁ ((Z₁ ⊗ Y₀) ◁ f₁ ≫ (β_ Z₁ Y₀).hom ▷ Y₁) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [tieCore, tensorδ, tensorμ]; monoidal

/-- `tieUnderlying` is `tieCore` of `tieLeft` and `tieRight`. -/
theorem tieUnderlying_eq_tieCore {X₀ Y₀ X₁ Y₁ : C} {A₀ T₀ T₁ B₁ : Tape C}
    (f₀ : A₀.obj ⊗ X₀ ⟶ Y₀ ⊗ T₀.obj) (f₁ : T₁.obj ⊗ X₁ ⟶ Y₁ ⊗ B₁.obj)
    (a₀ : Tape.Reindexing .unit A₀) (r : Tape.Reindexing T₀ T₁)
    (b₁ : Tape.Reindexing B₁ .unit) :
    tieUnderlying f₀ f₁ a₀ r b₁ =
      tieCore (tieLeft f₀ a₀.iso.hom r.iso.hom) (tieRight f₁ b₁.iso.hom) :=
  rfl

/-- The structure morphism $\mu$ of the product of the chains `0` and `1` is the interleaving
`tensorμ`. -/
theorem OneWayTaped.glue_μ (X Y : Fin 2 → C) :
    Functor.LaxMonoidal.μ (chainProduct (C := fun _ => C) (fun _ => 𝟭 C) 0 [1]) X Y =
      tensorμ (X 0) (X 1) (Y 0) (Y 1) := by
  change Functor.LaxMonoidal.μ ((Pi.eval (fun _ => C) 0 ⋙ 𝟭 C).prod'
    (Pi.eval (fun _ => C) 1 ⋙ 𝟭 C) ⋙ tensor C) X Y = _
  rw [Functor.LaxMonoidal.comp_μ]
  have h : Functor.LaxMonoidal.μ ((Pi.eval (fun _ => C) 0 ⋙ 𝟭 C).prod'
    (Pi.eval (fun _ => C) 1 ⋙ 𝟭 C)) X Y = 𝟙 _ := Prod.ext (by simp; rfl) (by simp; rfl)
  erw [h, Functor.map_id]
  exact Category.comp_id _

/-- The structure morphism $\delta$ of the product of the chains `0` and `1` is the inverse
interleaving `tensorδ`. -/
theorem OneWayTaped.glue_δ (X Y : Fin 2 → C) :
    Functor.OplaxMonoidal.δ (chainProduct (C := fun _ => C) (fun _ => 𝟭 C) 0 [1]) X Y =
      tensorδ (X 0) (X 1) (Y 0) (Y 1) := by
  change Functor.OplaxMonoidal.δ ((Pi.eval (fun _ => C) 0 ⋙ 𝟭 C).prod'
    (Pi.eval (fun _ => C) 1 ⋙ 𝟭 C) ⋙ tensor C) X Y = _
  rw [Functor.OplaxMonoidal.comp_δ]
  have h : Functor.OplaxMonoidal.δ ((Pi.eval (fun _ => C) 0 ⋙ 𝟭 C).prod'
    (Pi.eval (fun _ => C) 1 ⋙ 𝟭 C)) X Y = 𝟙 _ := Prod.ext (by simp; rfl) (by simp; rfl)
  erw [h, Functor.map_id]
  exact Category.id_comp _

/-- The glue of a product is the product of the glues, conjugated by the interleaving of the
chains, as the appendix "Monoidal Products of Taped Expressions" of
the paper describes. -/
theorem OneWayTaped.glue_map_tensorHom {X Y X' Y' : OneWayTaped C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    (OneWayTaped.glue C).map (f ⊗ₘ g) =
      tensorδ (X.chains 0) (X.chains 1) (X'.chains 0) (X'.chains 1) ≫
        ((OneWayTaped.glue C).map f ⊗ₘ (OneWayTaped.glue C).map g) ≫
          tensorμ (Y.chains 0) (Y.chains 1) (Y'.chains 0) (Y'.chains 1) := by
  rw [← OneWayTaped.glue_μ, ← OneWayTaped.glue_δ]
  exact FreeTapedCategory.lift_map_tensorHom _ _ f g

/-- Tying the cuts of a composite gives its glue when it does so for each factor. The tapes of
the composite cuts are $S \otimes Q$ on the chain `0` and $S' \otimes Q'$ on the chain `1`,
and the reindexing that matches them is the product of the two matchings. -/
theorem cutsTie_comp {X Y Z : Fin 2 → C} (f : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩)
    (g : (⟨Y⟩ : OneWayTaped C) ⟶ ⟨Z⟩) (hf : CutsTie f) (hg : CutsTie g) : CutsTie (f ≫ g) := by
  obtain ⟨t₀, t₁, a₀, r, b₁, h₀, h₁, h⟩ := hf
  obtain ⟨s₀, s₁, c₀, q, d₁, k₀, k₁, k⟩ := hg
  refine ⟨t₀.comp s₀, t₁.comp s₁, (Tape.Reindexing.leftUnitor .unit).symm.trans (c₀.tensor a₀),
    q.tensor r, (d₁.tensor b₁).trans (.leftUnitor .unit), ?_, ?_, ?_⟩
  · rw [Functor.map_comp, h₀, k₀]; rfl
  · rw [Functor.map_comp, h₁, k₁]; rfl
  · rw [Functor.map_comp, h, k]
    have e := tieCore_comp (tieLeft t₀.underlying a₀.iso.hom r.iso.hom)
      (tieRight t₁.underlying b₁.iso.hom) (tieLeft s₀.underlying c₀.iso.hom q.iso.hom)
      (tieRight s₁.underlying d₁.iso.hom)
    exact e.trans (congrArg₂ tieCore
      (tieLeft_comp t₀.underlying s₀.underlying a₀.iso.hom c₀.iso.hom r.iso.hom q.iso.hom).symm
      (tieRight_comp t₁.underlying s₁.underlying b₁.iso.hom d₁.iso.hom).symm)

/-- Tying the cuts of $f \otimes \mathrm{id}_Z$ gives its glue when it does so for `f`. -/
theorem cutsTie_whiskerRight {X Y : Fin 2 → C} (f : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩)
    (Z : Fin 2 → C) (hf : CutsTie f) : CutsTie (f ▷ (⟨Z⟩ : OneWayTaped C)) := by
  obtain ⟨t₀, t₁, a₀, r, b₁, h₀, h₁, h⟩ := hf
  refine ⟨t₀.whiskerRight (Z 0), t₁.whiskerRight (Z 1), a₀, r, b₁, ?_, ?_, ?_⟩
  · change (FreeTapedCategory.cut 0).map (f ⊗ₘ 𝟙 _) = _
    rw [FreeTapedCategory.cut_map_tensorHom_eq, h₀, Functor.map_id]
    change GB.whiskerRight (GB.mk t₀) _ ≫ GB.whiskerLeft _ (𝟙 _) = _
    rw [GB.whiskerLeft_id, Category.comp_id]; rfl
  · change (FreeTapedCategory.cut 1).map (f ⊗ₘ 𝟙 _) = _
    rw [FreeTapedCategory.cut_map_tensorHom_eq, h₁, Functor.map_id]
    change GB.whiskerRight (GB.mk t₁) _ ≫ GB.whiskerLeft _ (𝟙 _) = _
    rw [GB.whiskerLeft_id, Category.comp_id]; rfl
  · change (OneWayTaped.glue C).map (f ⊗ₘ 𝟙 _) = _
    rw [OneWayTaped.glue_map_tensorHom, Functor.map_id, h]
    have e := tieCore_whiskerRight (Z₀ := Z 0) (Z₁ := Z 1)
      (tieLeft t₀.underlying a₀.iso.hom r.iso.hom) (tieRight t₁.underlying b₁.iso.hom)
    refine Eq.trans ?_ ((congrArg₂ tieCore (tieLeft_whiskerRight t₀ (Z 0) a₀.iso.hom r.iso.hom)
      (tieRight_whiskerRight t₁ (Z 1) b₁.iso.hom)).trans e).symm
    erw [tensorHom_id]
    rfl

/-- Tying the cuts of $\mathrm{id}_Z \otimes f$ gives its glue when it does so for `f`. -/
theorem cutsTie_whiskerLeft {X Y : Fin 2 → C} (Z : Fin 2 → C)
    (f : (⟨X⟩ : OneWayTaped C) ⟶ ⟨Y⟩) (hf : CutsTie f) : CutsTie ((⟨Z⟩ : OneWayTaped C) ◁ f) := by
  obtain ⟨t₀, t₁, a₀, r, b₁, h₀, h₁, h⟩ := hf
  refine ⟨t₀.whiskerLeft (Z 0), t₁.whiskerLeft (Z 1), a₀, r, b₁, ?_, ?_, ?_⟩
  · change (FreeTapedCategory.cut 0).map (𝟙 _ ⊗ₘ f) = _
    rw [FreeTapedCategory.cut_map_tensorHom_eq, h₀, Functor.map_id]
    change GB.whiskerRight (𝟙 _) _ ≫ GB.whiskerLeft _ (GB.mk t₀) = _
    rw [GB.id_whiskerRight, Category.id_comp]; rfl
  · change (FreeTapedCategory.cut 1).map (𝟙 _ ⊗ₘ f) = _
    rw [FreeTapedCategory.cut_map_tensorHom_eq, h₁, Functor.map_id]
    change GB.whiskerRight (𝟙 _) _ ≫ GB.whiskerLeft _ (GB.mk t₁) = _
    rw [GB.id_whiskerRight, Category.id_comp]; rfl
  · change (OneWayTaped.glue C).map (𝟙 _ ⊗ₘ f) = _
    rw [OneWayTaped.glue_map_tensorHom, Functor.map_id, h]
    have e := tieCore_whiskerLeft (Z₀ := Z 0) (Z₁ := Z 1)
      (tieLeft t₀.underlying a₀.iso.hom r.iso.hom) (tieRight t₁.underlying b₁.iso.hom)
    refine Eq.trans ?_ ((congrArg₂ tieCore (tieLeft_whiskerLeft t₀ (Z 0) a₀.iso.hom r.iso.hom)
      (tieRight_whiskerLeft t₁ (Z 1) b₁.iso.hom)).trans e).symm
    erw [id_tensorHom]
    rfl

/-- Tying the cuts of every taped expression gives its glue, by induction on the expression. -/
theorem cutsTie_expression :
    ∀ {X Y : OneWayTaped C} (e : FreeTapedCategory.Expression X Y),
      CutsTie (X := X.chains) (Y := Y.chains) (FreeTapedCategory.homOf e)
  | _, _, .base f => cutsTie_base f
  | _, _, .transfer (.mk α s t P Q h) => by
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact cutsTie_transfer α P
  | _, _, .comp f g => cutsTie_comp _ _ (cutsTie_expression f) (cutsTie_expression g)
  | _, _, .tensor f g => by
      change CutsTie (FreeTapedCategory.homOf f ⊗ₘ FreeTapedCategory.homOf g)
      rw [tensorHom_def]
      exact cutsTie_comp _ _ (cutsTie_whiskerRight _ _ (cutsTie_expression f))
        (cutsTie_whiskerLeft _ _ (cutsTie_expression g))

variable (C) in
/-- The claim of the paper that the glue of a taped expression is its cuts
tied along their shared slots, on two chains that pass values one way. Every morphism of
`OneWayTaped C` satisfies `CutsTie`, so `CutsTieConjecture` holds. The representatives of
the cuts are the actual cuts. The reindexing that matches the two tapes keeps the name and
the object of every slot, and it is chosen existentially. Tapes may repeat a slot name, and
then the theorem gives some matching by name, which need not follow the transfers. -/
theorem cutsTie : CutsTieConjecture C := by
  intro X Y e
  induction e using Quotient.inductionOn with
  | h e => exact cutsTie_expression e

end Symmetric

end LeanNCD
