/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.Optic
import para.registries.ReverseDerivative

/-!
# Backpropagation as a functor

*Models are Morphisms*, the paper, appendix "Optics, Lenses and Reverse
Derivatives", paragraph "Lenses and reverse derivatives": the chain rule of a reverse
derivative makes `f ↦ (f, R[f])` a functor `C ⥤ Lens C`, which is backpropagation as a
functor in the sense of Fong, Spivak and Tuyéras and of Cruttwell et al. `backprop` is that
functor, and `backpropOptic` composes it with `Lens.toOptic`, which is the paper's
`Φ ∘ D_R`.

The paragraph "Choosing the residual" of the same appendix replaces the residual `X` of
the lens by any object that the reverse map factors through. `ResidualChoice` holds such a
factorization, and `ResidualChoice.toOptic_eq` proves that it gives the same optic. The
saved value sits on the right of the forward map and of the incoming value of the reverse
map, as the authors ruled on 2026-11-26. `para/processing/SavedValue.lean` builds a component of
a network from such a choice and relates it to the expression $D_R(f)$.

the diagram library's counterpart is `para/processing/backprop.py:forward_backward`, which returns the
forward pass with its residual dropped to a tape and the backward pass that grabs it, and
`para/registries/derivative.py:Residual`, which declares the residual of each operator.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Backpropagation as a functor, `f ↦ (f, R[f]) : C ⥤ Lens C`. An object `X` goes to
`X ⊠ X^op`, so the reverse chain carries a value of the same object as the forward chain.
The functor laws are RD.3 on the identity and RD.5, the chain rule. -/
def backprop [ReverseDerivative C] : C ⥤ Lens C where
  obj X := ⟨X, X⟩
  map f := ⟨f, ReverseDerivative.R f⟩
  map_id X := Lens.hom_ext rfl (ReverseDerivative.R_id X)
  map_comp f g := Lens.hom_ext rfl (ReverseDerivative.R_comp f g)

/-- The forward map of `backprop.map f` is `f`. -/
@[simp]
lemma backprop_map_fwdMap [ReverseDerivative C] {X Y : C} (f : X ⟶ Y) :
    (backprop.map f).fwdMap = f := rfl

/-- The reverse map of `backprop.map f` is the reverse derivative $R[f]$. -/
@[simp]
lemma backprop_map_revMap [ReverseDerivative C] {X Y : C} (f : X ⟶ Y) :
    (backprop.map f).revMap = ReverseDerivative.R f := rfl

/-- A choice of residual for a lens `(f, f♯)`, from the paragraph "Choosing the residual" of
the paper. The forward chain saves `save x : M` in place of `x`, on the right of its output,
`lift f save : X ⟶ Y ⊗ M`. The reverse map `revMap : Z ⊗ M ⟶ W` reads the incoming value and
then the saved value, which is the order in which the reverse chain of the two-chain category
holds them when the saved value is on the right, as the authors ruled on 2026-11-26. The
factorization `(x, z) ↦ revMap (z, save x) = f♯ (x, z)` is the condition under which the
saved value suffices. the diagram library's counterpart is `para/registries/derivative.py:Residual`, which
is declared a-priori per operator. -/
structure ResidualChoice {X W Y Z : C} (f : X ⟶ Y) (fSharp : X ⊗ Z ⟶ W) where
  residual : C
  save : X ⟶ residual
  revMap : Z ⊗ residual ⟶ W
  factor : lift (snd X Z) (fst X Z ≫ save) ≫ revMap = fSharp

variable [BraidedCategory C]

/-- Backpropagation into optics, `Φ ∘ D_R` of the paper. Its value at `f` is the optic
`⟨Δ_X ; (f ⊗ 𝟙_X) | R[f]⟩_X`, whose residual is the input `X`. -/
def backpropOptic [ReverseDerivative C] : C ⥤ Optic C :=
  backprop ⋙ Lens.toOptic

/-- Gluing the reverse derivative expression `D_R(f)` gives the forward pass followed by the
backward pass, `(Δ_X ; (f ⊗ 𝟙_X) ⊗ 𝟙_Y) ; (𝟙_Y ⊗ R[f]) : X ⊗ Y ⟶ Y ⊗ X`. -/
lemma ev_backpropOptic [ReverseDerivative C] {X Y : C} (f : X ⟶ Y) :
    Optic.ev (backpropOptic.map f) =
      lift f (𝟙 X) ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ReverseDerivative.R f := rfl

/-- A choice of residual gives the same optic as the lens. Each choice is a different
representative of one morphism of `Optic C`, so it describes the same backward pass with a
different memory cost. The braiding puts the saved value on the left of the reverse map,
where `Optic.Rep` reads it. -/
lemma ResidualChoice.toOptic_eq {X W Y Z : C} {f : X ⟶ Y} {fSharp : X ⊗ Z ⟶ W}
    (choice : ResidualChoice f fSharp) :
    Optic.mk' choice.residual (lift f choice.save) ((β_ choice.residual Z).hom ≫ choice.revMap) =
      Lens.toOptic.map (Lens.mk' f fSharp) :=
  Optic.Rep.toHom_eq_of_slide (A := ⟨X, W⟩) (B := ⟨Y, Z⟩) choice.save
    (lift f choice.save) _ (lift f (𝟙 X)) fSharp
    (by ext <;> simp) (by
      refine choice.factor.symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ choice.revMap) ?_
      ext <;> simp [braiding_hom_fst])

/-- The residual of a reverse derivative chosen per operator, as the diagram library's registry
chooses it, gives the same optic as `backpropOptic`. -/
lemma ResidualChoice.toOptic_eq_backpropOptic [ReverseDerivative C] {X Y : C} {f : X ⟶ Y}
    (choice : ResidualChoice f (ReverseDerivative.R f)) :
    Optic.mk' choice.residual (lift f choice.save) ((β_ choice.residual Y).hom ≫ choice.revMap) =
      backpropOptic.map f :=
  choice.toOptic_eq

end LeanNCD
