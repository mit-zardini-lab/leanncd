/-
Written by Claude Fable 5.2 (coordinator), effort not exposed to the model, 2026-11-26.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Quotient

/-!
# Congruence over the glue

The authors ruled on 2026-11-26 that two taped expressions are congruent when they have the
same glue. Congruent expressions are different morphisms of the taped category, since their
cuts differ. `GlueCongruent G f g` states the congruence for a functor `G`, which is the glue
of a taped category, or the functor $\Phi$ into optics for the two-chain category of
the paper. The relation is the kernel of `G`. It is an
equivalence, and composition, whiskering and the monoidal product respect it.
`MonoidalCongruence r` is the closure of a relation `r` on the morphisms of a monoidal
category under composition, the monoidal product, symmetry and transitivity, and
`MonoidalCongruence.glueCongruent` proves it sound for every strong monoidal functor that is
sound on `r`.
the project notes, Copying and Saving in the Taped Category.md` holds the ruling.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v v' u u'

variable {𝒞 : Type u} [Category.{v} 𝒞] {D : Type u'} [Category.{v'} D]

/-- Two morphisms are congruent over the functor `G` when `G` sends them to the same
morphism. For the glue of a taped category, congruent expressions have the same glue. -/
def GlueCongruent (G : 𝒞 ⥤ D) {X Y : 𝒞} (f g : X ⟶ Y) : Prop :=
  G.map f = G.map g

namespace GlueCongruent

variable {G : 𝒞 ⥤ D} {X Y Z : 𝒞}

/-- Every morphism is congruent to itself. -/
theorem refl (f : X ⟶ Y) : GlueCongruent G f f := rfl

/-- Congruence is symmetric. -/
theorem symm {f g : X ⟶ Y} (h : GlueCongruent G f g) : GlueCongruent G g f := Eq.symm h

/-- Congruence is transitive. -/
theorem trans {f g k : X ⟶ Y} (h : GlueCongruent G f g) (h' : GlueCongruent G g k) :
    GlueCongruent G f k := Eq.trans h h'

/-- Equal morphisms are congruent. -/
theorem of_eq {f g : X ⟶ Y} (h : f = g) : GlueCongruent G f g := congrArg G.map h

/-- Composition respects congruence. -/
theorem comp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (hf : GlueCongruent G f f')
    (hg : GlueCongruent G g g') : GlueCongruent G (f ≫ g) (f' ≫ g') := by
  unfold GlueCongruent at *
  rw [G.map_comp, G.map_comp, hf, hg]

end GlueCongruent

section Monoidal

variable [MonoidalCategory 𝒞] [MonoidalCategory D] {G : 𝒞 ⥤ D} [G.Monoidal]

/-- The monoidal product respects congruence over a monoidal functor. -/
theorem GlueCongruent.tensorHom {X Y X' Y' : 𝒞} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'}
    (hf : GlueCongruent G f f') (hg : GlueCongruent G g g') :
    GlueCongruent G (f ⊗ₘ g) (f' ⊗ₘ g') := by
  unfold GlueCongruent at *
  rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, hf, hg]

/-- Whiskering on the right respects congruence over a monoidal functor. -/
theorem GlueCongruent.whiskerRight {X Y : 𝒞} {f f' : X ⟶ Y} (hf : GlueCongruent G f f')
    (Z : 𝒞) : GlueCongruent G (f ▷ Z) (f' ▷ Z) := by
  unfold GlueCongruent at *
  rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, hf]

/-- Whiskering on the left respects congruence over a monoidal functor. -/
theorem GlueCongruent.whiskerLeft (Z : 𝒞) {X Y : 𝒞} {f f' : X ⟶ Y}
    (hf : GlueCongruent G f f') : GlueCongruent G (Z ◁ f) (Z ◁ f') := by
  unfold GlueCongruent at *
  rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, hf]

end Monoidal

namespace GlueCongruent

variable {G : 𝒞 ⥤ D}

/-- Congruence over `G` is an equivalence relation on the morphisms `X ⟶ Y`. -/
theorem equivalence (X Y : 𝒞) : Equivalence (GlueCongruent G (X := X) (Y := Y)) :=
  ⟨refl, symm, trans⟩

/-- The setoid of the morphisms `X ⟶ Y` under congruence over `G`. Its quotient is the image
of `G` on `X ⟶ Y`. -/
def setoid (G : 𝒞 ⥤ D) (X Y : 𝒞) : Setoid (X ⟶ Y) :=
  ⟨GlueCongruent G, equivalence X Y⟩

/-- Congruence over `G` precomposed with a functor `H` is congruence over `H ⋙ G` of the
morphisms before `H`. -/
theorem of_comp {E : Type*} [Category E] {H : E ⥤ 𝒞} {X Y : E} {f g : X ⟶ Y}
    (h : GlueCongruent G (H.map f) (H.map g)) : GlueCongruent (H ⋙ G) f g := h

/-- Morphisms that are heterogeneously equal to congruent morphisms are congruent. This
transports a congruence along equalities of the domain and the codomain. -/
theorem of_heq {X Y X' Y' : 𝒞} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : f ≍ f') (hg : g ≍ g') (h : GlueCongruent G f g) : GlueCongruent G f' g' := by
  subst hX hY
  cases eq_of_heq hf
  cases eq_of_heq hg
  exact h

/-- A functor sends heterogeneously equal morphisms to heterogeneously equal morphisms. -/
theorem map_heq (G : 𝒞 ⥤ D) {X Y X' Y' : 𝒞} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : f ≍ f') : G.map f ≍ G.map f' := by
  subst hX hY
  cases eq_of_heq hf
  rfl

/-- Two morphisms that a functor `G` sends to the images of congruent morphisms, up to
equalities of the domain and the codomain, are congruent. -/
theorem map_eq {X Y X' Y' : 𝒞} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (hf : f ≍ f') (hg : g ≍ g') : GlueCongruent G f g ↔ GlueCongruent G f' g' :=
  ⟨of_heq hX hY hf hg, of_heq hX.symm hY.symm hf.symm hg.symm⟩

end GlueCongruent

/-- The closure of a relation `r` on the morphisms of a monoidal category under
composition, the monoidal product, symmetry and transitivity. Two morphisms are related when
a finite sequence of instances of `r`, each inside a context built by composition and the
monoidal product, carries one to the other. The laws of the category hold as equalities of
morphisms, so `refl` contains them. -/
inductive MonoidalCongruence [MonoidalCategory 𝒞] (r : HomRel 𝒞) : HomRel 𝒞
  | of {X Y : 𝒞} {f g : X ⟶ Y} : r f g → MonoidalCongruence r f g
  | refl {X Y : 𝒞} (f : X ⟶ Y) : MonoidalCongruence r f f
  | symm {X Y : 𝒞} {f g : X ⟶ Y} : MonoidalCongruence r f g → MonoidalCongruence r g f
  | trans {X Y : 𝒞} {f g k : X ⟶ Y} :
      MonoidalCongruence r f g → MonoidalCongruence r g k → MonoidalCongruence r f k
  | comp {X Y Z : 𝒞} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
      MonoidalCongruence r f f' → MonoidalCongruence r g g' →
        MonoidalCongruence r (f ≫ g) (f' ≫ g')
  | tensor {X Y X' Y' : 𝒞} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'} :
      MonoidalCongruence r f f' → MonoidalCongruence r g g' →
        MonoidalCongruence r (f ⊗ₘ g) (f' ⊗ₘ g')

namespace MonoidalCongruence

variable [MonoidalCategory 𝒞] {r r' : HomRel 𝒞}

/-- Equal morphisms are related. -/
theorem of_eq {X Y : 𝒞} {f g : X ⟶ Y} (h : f = g) : MonoidalCongruence r f g :=
  h ▸ refl f

/-- Whiskering on the left keeps the relation. -/
theorem whiskerLeft (Z : 𝒞) {X Y : 𝒞} {f g : X ⟶ Y} (h : MonoidalCongruence r f g) :
    MonoidalCongruence r (Z ◁ f) (Z ◁ g) := by
  rw [← id_tensorHom, ← id_tensorHom]
  exact (refl (𝟙 Z)).tensor h

/-- Whiskering on the right keeps the relation. -/
theorem whiskerRight {X Y : 𝒞} {f g : X ⟶ Y} (h : MonoidalCongruence r f g) (Z : 𝒞) :
    MonoidalCongruence r (f ▷ Z) (g ▷ Z) := by
  rw [← tensorHom_id, ← tensorHom_id]
  exact h.tensor (refl (𝟙 Z))

/-- The closure is monotone in the generating relation. -/
theorem mono (hr : ∀ {X Y : 𝒞} {f g : X ⟶ Y}, r f g → r' f g) {X Y : 𝒞} {f g : X ⟶ Y}
    (h : MonoidalCongruence r f g) : MonoidalCongruence r' f g := by
  induction h with
  | of h => exact of (hr h)
  | refl f => exact refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

/-- The closure of the closure is the closure. -/
theorem closure {X Y : 𝒞} {f g : X ⟶ Y} (h : MonoidalCongruence (MonoidalCongruence r) f g) :
    MonoidalCongruence r f g := by
  induction h with
  | of h => exact h
  | refl f => exact refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

/-- A strong monoidal functor that identifies the two sides of every instance of `r`
identifies the two sides of every instance of the closure. -/
theorem glueCongruent [MonoidalCategory D] {G : 𝒞 ⥤ D} [G.Monoidal]
    (hr : ∀ {X Y : 𝒞} {f g : X ⟶ Y}, r f g → GlueCongruent G f g) {X Y : 𝒞} {f g : X ⟶ Y}
    (h : MonoidalCongruence r f g) : GlueCongruent G f g := by
  induction h with
  | of h => exact hr h
  | refl f => exact GlueCongruent.refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensorHom ih₂

/-- A strong monoidal functor `H` carries the closure of `r` into the closure of any relation
`r'` that contains the image of `r` under `H`. -/
theorem map {E : Type*} [Category E] [MonoidalCategory E] {H : 𝒞 ⥤ E} [H.Monoidal]
    {r' : HomRel E}
    (hr : ∀ {X Y : 𝒞} {f g : X ⟶ Y}, r f g → MonoidalCongruence r' (H.map f) (H.map g))
    {X Y : 𝒞} {f g : X ⟶ Y} (h : MonoidalCongruence r f g) :
    MonoidalCongruence r' (H.map f) (H.map g) := by
  induction h with
  | of h => exact hr h
  | refl f => exact refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ =>
    rw [H.map_comp, H.map_comp]
    exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ =>
    rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor]
    exact (refl _).comp ((ih₁.tensor ih₂).comp (refl _))

end MonoidalCongruence

end LeanNCD
