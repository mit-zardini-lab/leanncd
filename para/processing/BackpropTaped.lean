/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.OpticNormalForm
import para.processing.Backprop

/-!
# Backpropagation as a multidirectional taped expression

*Models are Morphisms*, the paper, appendix "Optics, Lenses and Reverse
Derivatives", writes the reverse derivative of `f : X ⟶ Y` as a multidirectional taped
expression $D_R(f) : X \boxtimes X^{\mathrm{op}} \to Y \boxtimes Y^{\mathrm{op}}$. The
forward chain copies `X` and runs `f` on one copy. A transfer saves the other copy on the
forward chain and loads it on the reverse chain, where $R[f]$ reads it beside the incoming
value at `Y`. The paper states that $\Phi(D_R(f))$ is the lens $(f, R[f])$ and that
$\Phi \circ D_R$ is a functor because the chain rule holds. That functor is
backpropagation as a functor.

`reverseDerivativeExpression` is $D_R(f)$, with the saved input `X` to the right of `Y` on both
chains, as the authors ruled on 2026-11-26. It is the normal form `normalExpression` of
`para/algebra/OpticNormalForm.lean` with saved value `X`, and its reverse part is
`reverseDerivativeRight f`, the reverse derivative reading the incoming value first.
`toLens_reverseDerivativeExpression` proves that its lens is `backprop.map f`.
`backpropTapedLens` and `backpropTaped` are the functors `f ↦ toLens(D_R(f))` and
`f ↦ Φ(D_R(f))`, equal to `backprop` and `backpropOptic`. The chain rule is their law of
composition: `toOptic_reverseDerivativeExpression_comp` proves
$\Phi(D_R(f ; g)) = \Phi(D_R(f) ; D_R(g))$, although $D_R(f) ; D_R(g)$ has two transfers and
$D_R(f ; g)$ has one. `reverseDerivativeExpression_comp_ne` proves that the two expressions
differ in the free construction `MultidirectionalCategory C`, which does not impose the
relations (A2) and (A3) of the paper. `para/processing/SavedValue.lean` relates $D_R(f)$ to
the components that choose a narrower saved value.

The main chain is where backpropagation takes place. Its category `C` is the category the
paper takes to be BS^det, the deterministic part of BS, once the random operations have been
moved into seeds. The hypotheses that allow the reverse pass are the cartesian structure of
`C`, which supplies the copy of `X`, and `ReverseDerivative C`, whose fields RD.3 on the
identity and RD.5 make `f ↦ (f, R[f])` a functor. The vault note
the project notes for Backpropagation.md` collects the analytic conditions on
the operators that the Lean code leaves as hypotheses.

the diagram library's counterpart is `para/processing/backprop.py:forward_backward`. Its forward pass drops
the residual `X` to a tape and its backward pass grabs it, which are the two ends of the
transfer here.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MultidirectionalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [ReverseDerivative C]

/-- The reverse derivative with its arguments in the order of the reverse chain,
`R'[f] : Y ⊗ X ⟶ X`, `(dy, x) ↦ R[f](x, dy)`. The reverse chain of $D_R(f)$ reads the incoming
value at `Y` and then the saved input `X`, since the saved value sits on the right. -/
def reverseDerivativeRight {X Y : C} (f : X ⟶ Y) : Y ⊗ X ⟶ X :=
  lift (snd Y X) (fst Y X) ≫ ReverseDerivative.R f

/-- The expression
$D_R(f) = ((\Delta_X ; (f \otimes \mathrm{id}_X)) \boxtimes R'[f]^{\mathrm{op}}) ;
(\mathrm{id}_{Y \boxtimes Y^{\mathrm{op}}} \otimes \tau(X)) ; \rho : X \boxtimes
X^{\mathrm{op}} \to Y \boxtimes Y^{\mathrm{op}}$ of the paper, with the transfer of the copy of
`X` under the slot `α` and the saved input `X` on the right of both chains, as the authors ruled
on 2026-11-26.

The base morphism $(\Delta_X ; (f \otimes \mathrm{id}_X)) \boxtimes R'[f]^{\mathrm{op}}$ has
the forward codomain $Y \otimes X$ and the reverse codomain $(Y \otimes X)^{\mathrm{op}}$,
since $R'[f] = \sigma ; R[f] : Y \otimes X \to X$ reads the incoming value and then the saved
input. The comparison `tensorObjIso` of (A1) splits $(Y \otimes X) \boxtimes (Y \otimes
X)^{\mathrm{op}}$ into $(Y \boxtimes Y^{\mathrm{op}}) \otimes (X \boxtimes X^{\mathrm{op}})$.
The transfer $\tau(X)$ then saves the copy and loads it on the reverse chain, and the last
base morphism, the right unitor $\rho$, removes the unit left by the transfer.

The paper, the paper line 107, writes
$((\Delta_X ; (f \otimes \mathrm{id}_X)) \boxtimes R[f]^{\mathrm{op}}) ;
(\mathrm{id}_{Y \boxtimes Y^{\mathrm{op}}} \otimes \tau(X))$, which is this orientation.
Its line still needs two changes: the reverse part reads $Y \otimes X$, so it is
$R'[f] = \sigma_{Y,X} ; R[f]$ and not $R[f] : X \otimes Y \to X$, and the codomain needs the
right unitor. -/
def reverseDerivativeExpression (α : UID) {X Y : C} (f : X ⟶ Y) : obj X X ⟶ obj Y Y :=
  base (lift f (𝟙 X)) (reverseDerivativeRight f) ≫ whiskeredTransfer α Y Y X

omit [ReverseDerivative C] in
/-- $D_R(f)$ is the normal form with saved value `X`, forward part $\Delta_X ; (f \otimes
\mathrm{id}_X)$ and reverse part $R'[f]$. -/
theorem reverseDerivativeExpression_eq_normalExpression [ReverseDerivative C] (α : UID)
    {X Y : C} (f : X ⟶ Y) :
    reverseDerivativeExpression α f =
      normalExpression α X (lift f (𝟙 X)) (reverseDerivativeRight f) := rfl

/-- The lens of $D_R(f)$ is $(f, R[f])$, the value of `backprop` at `f`. -/
theorem toLens_reverseDerivativeExpression (α : UID) {X Y : C} (f : X ⟶ Y) :
    toLens.map (reverseDerivativeExpression α f) = backprop.map f := by
  rw [reverseDerivativeExpression_eq_normalExpression, toLens_normalExpression]
  ext
  · simp [Lens.mk']
  · change lift (snd X Y) (fst X Y ≫ lift f (𝟙 X) ≫ snd Y X) ≫ lift (snd Y X) (fst Y X) ≫
      ReverseDerivative.R f = ReverseDerivative.R f
    rw [← Category.assoc]
    conv_rhs => rw [← Category.id_comp (ReverseDerivative.R f)]
    refine congrArg (· ≫ ReverseDerivative.R f) ?_
    ext <;> simp

/-- Backpropagation as a functor into lenses, `f ↦ toLens(D_R(f)) : C ⥤ Lens C`. Its functor
laws are those of `backprop`, which are the chain rule RD.5 and RD.3 on the identity. -/
def backpropTapedLens (α : UID) : C ⥤ Lens C where
  obj X := ⟨X, X⟩
  map f := toLens.map (reverseDerivativeExpression α f)
  map_id X := by
    rw [toLens_reverseDerivativeExpression, backprop.map_id]
    rfl
  map_comp f g := by
    rw [toLens_reverseDerivativeExpression, toLens_reverseDerivativeExpression,
      toLens_reverseDerivativeExpression, backprop.map_comp]
    rfl

/-- The functor `f ↦ toLens(D_R(f))` is the backpropagation functor `backprop` of
`para/processing/Backprop.lean`. -/
theorem backpropTapedLens_eq (α : UID) : backpropTapedLens (C := C) α = backprop :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f =>
    (toLens_reverseDerivativeExpression α f).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- The chain rule as functoriality, in lenses: the lens of $D_R(f ; g)$ is the lens of the
composite $D_R(f) ; D_R(g)$. The two expressions differ in the free construction
`MultidirectionalCategory C`, since the composite has two transfers. -/
theorem toLens_reverseDerivativeExpression_comp (α α' α'' : UID) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    toLens.map (reverseDerivativeExpression α'' (f ≫ g)) =
      toLens.map (reverseDerivativeExpression α f ≫ reverseDerivativeExpression α' g) := by
  rw [Functor.map_comp, toLens_reverseDerivativeExpression, toLens_reverseDerivativeExpression,
    toLens_reverseDerivativeExpression, backprop.map_comp]
  rfl

omit [ReverseDerivative C] in
/-- $D_R$ is not a functor into the free construction `MultidirectionalCategory C` of the
two-chain category. The free construction does not impose the relations (A2) and (A3) of
the paper. In it $D_R(f) ; D_R(g)$ has two transfers and $D_R(f ; g)$ has
one, so the two expressions differ. After $\Phi$ they are equal, by
`toOptic_reverseDerivativeExpression_comp`. -/
theorem reverseDerivativeExpression_comp_ne [ReverseDerivative C] (α α' α'' : UID) {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    reverseDerivativeExpression α'' (f ≫ g) ≠
      reverseDerivativeExpression α f ≫ reverseDerivativeExpression α' g := fun h =>
  (by decide : (1 : ℕ) ≠ 2) (congrArg transferCount.map h)

variable [BraidedCategory C]

/-- $\Phi(D_R(f))$ is the optic of the lens $(f, R[f])$, the value of `backpropOptic`. -/
theorem toOptic_reverseDerivativeExpression (α : UID) {X Y : C} (f : X ⟶ Y) :
    toOptic.map (reverseDerivativeExpression α f) = backpropOptic.map f := by
  exact congrArg Lens.toOptic.map (toLens_reverseDerivativeExpression α f)

/-- Backpropagation as a functor, `f ↦ Φ(D_R(f)) : C ⥤ Optic C`. The expression `D_R` is
not a functor into the free construction `MultidirectionalCategory C` of the two-chain
category, where the relations (A2) and (A3) of the paper are not imposed.
In the free construction the composite of two such expressions carries two transfers where
`D_R(f ; g)` carries one. The composite with `Φ` is a functor, because it equals
`backpropOptic`, whose laws are the chain rule RD.5 and RD.3 on the identity. -/
def backpropTaped (α : UID) : C ⥤ Optic C where
  obj X := ⟨X, X⟩
  map f := toOptic.map (reverseDerivativeExpression α f)
  map_id X := by
    rw [toOptic_reverseDerivativeExpression, backpropOptic.map_id]
    rfl
  map_comp f g := by
    rw [toOptic_reverseDerivativeExpression, toOptic_reverseDerivativeExpression,
      toOptic_reverseDerivativeExpression, backpropOptic.map_comp]
    rfl

/-- The chain rule as functoriality: $\Phi(D_R(f ; g)) = \Phi(D_R(f) ; D_R(g))$. -/
theorem toOptic_reverseDerivativeExpression_comp (α α' α'' : UID) {X Y Z : C} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    toOptic.map (reverseDerivativeExpression α'' (f ≫ g)) =
      toOptic.map (reverseDerivativeExpression α f ≫ reverseDerivativeExpression α' g) :=
  congrArg Lens.toOptic.map (toLens_reverseDerivativeExpression_comp α α' α'' f g)

/-- The functor `f ↦ Φ(D_R(f))` is the backpropagation functor `backpropOptic` of
`para/processing/Backprop.lean`. -/
theorem backpropTaped_eq (α : UID) : backpropTaped (C := C) α = backpropOptic :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f =>
    (toOptic_reverseDerivativeExpression α f).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- Gluing $D_R(f)$ gives the forward pass followed by the backward pass,
`(Δ_X ; (f ⊗ 𝟙_X) ⊗ 𝟙_Y) ; (𝟙_Y ⊗ R[f])`, as the paper states. -/
theorem glue_reverseDerivativeExpression (α : UID) {X Y : C} (f : X ⟶ Y) :
    glue (reverseDerivativeExpression α f) =
      lift f (𝟙 X) ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ReverseDerivative.R f := by
  rw [glue, toOptic_reverseDerivativeExpression]
  exact ev_backpropOptic f

end LeanNCD
