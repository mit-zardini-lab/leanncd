/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.processing.BackpropTaped
import para.algebra.GlueCongruent
import para.algebra.TransferMoveOptic

/-!
# Components that choose their saved value

The authors ruled on 2026-11-26 that the saved value of an optic sits on the right of its forward
map, $X \to Y \otimes M$, and that each component chooses it: the exponential saves its
output, and a linear layer saves nothing for the cotangent of its input
(the project notes, Copying and Saving in the Taped Category.md`, section "The saved
value sits on the right and is chosen per component"). The standard optic of *Models are
Morphisms*, the paper, which saves the input, is recovered "by the rules of
a Cartesian category and the glue reorder".

`SavingComponent X Y` is a component with a saved object `M`, a forward map
`fwd : X ⟶ Y ⊗ M` and a backward map `bwd : Y ⊗ M ⟶ X`, which reads the cotangent of `Y` and
the saved value and gives the cotangent of `X`. Its taped expression
`SavingComponent.expression α` is the normal form `normalExpression` of
`para/algebra/OpticNormalForm.lean`. `SavingComponent.glue_expression` states that its glue is
the forward value beside the backward value, the backward pass that frameworks run.

The instances are `SavingComponent.inputSaving` (the standard optic, which saves the input;
`SavingComponent.standard f` is the case of the reverse derivative, whose expression is
$D_R(f)$), `SavingComponent.ofOutput` (exp-like: saves the output),
`SavingComponent.ofNothing` (linear-like: saves the unit) and
`SavingComponent.ofResidualChoice` (saves the value of a `ResidualChoice` of
`para/processing/Backprop.lean`).

The congruence with the standard optic is proved in two named steps, as the authors' sentence
reads. `cartesian_copy_save` is the cartesian law $\Delta_X ; (f \otimes m) = \Delta_X ;
(f \otimes \mathrm{id}_X) ; (\mathrm{id}_Y \otimes m)$, an equality of morphisms. The second
step is one element of the closure `TwoChainMoveCongruence` of the symbolic transfer rule of
`para/algebra/TransferMoveOptic.lean`, which moves `m` from the forward chain before the
transfer to the reverse chain after it. `ofResidualChoice_transferMoveCongruent` states the
result as a relation of the closure: every component of a choice of residual is related to the
standard component, and so to $D_R(f)$ by
`ofResidualChoice_transferMoveCongruent_reverseDerivative`.
The rule covers the reorderings of backpropagation in this sense. `transferMove_twoChain` and
`glueCongruent_ofResidualChoice` follow from the soundness of the closure for $\Phi$,
`TwoChainMoveCongruence.glueCongruent`, and `expression_comp_glueCongruent` extends the
congruence to a network of components by the chain rule. `transferMove_twoChain_ne` and
`ofOutput_expression_ne_inputSaving` prove that the move is no equation of the free
construction: the two related expressions are different morphisms.

the diagram library's counterpart is `para/registries/derivative.py:Residual`, which declares the residual
of each operator.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MultidirectionalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- A component of a network with a chosen saved value. The forward map saves `saved` on the
right of its output, and the backward map reads the cotangent of `Y` and then the saved value,
and gives the cotangent of `X`. The cotangent objects are the objects themselves, as for
`backprop`. -/
structure SavingComponent (X Y : C) where
  saved : C
  fwd : X ⟶ Y ⊗ saved
  bwd : Y ⊗ saved ⟶ X

namespace SavingComponent

variable {X Y Z : C}

/-- The taped expression of a component, the normal form
$(\mathrm{fwd} \boxtimes \mathrm{bwd}^{\mathrm{op}}) ; (\mathrm{id} \otimes \tau(M)) ; \rho$,
which transfers the saved value under the slot `α`. -/
def expression (α : UID) (c : SavingComponent X Y) : obj X X ⟶ obj Y Y :=
  normalExpression α c.saved c.fwd c.bwd

/-- The lens of a component: the forward value, and the backward map applied to the incoming
cotangent and the saved value. -/
def lens (c : SavingComponent X Y) : (⟨X, X⟩ : Lens C) ⟶ ⟨Y, Y⟩ :=
  Lens.mk' (c.fwd ≫ fst Y c.saved)
    (CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ c.fwd ≫ snd Y c.saved) ≫ c.bwd)

/-- `toLens` sends the expression of a component to its lens. -/
theorem toLens_expression (α : UID) (c : SavingComponent X Y) :
    toLens.map (c.expression α) = c.lens :=
  toLens_normalExpression α c.saved c.fwd c.bwd

/-- The composite of two components. The saved values multiply, `M ⊗ N`. The forward map runs
`c.fwd` and then `d.fwd` on its output, and the backward map runs `d.bwd` on the incoming
cotangent and `N`, and then `c.bwd` on the result and `M`. -/
def comp (c : SavingComponent X Y) (d : SavingComponent Y Z) : SavingComponent X Z where
  saved := c.saved ⊗ d.saved
  fwd := c.fwd ≫ CartesianMonoidalCategory.lift (fst _ _ ≫ d.fwd ≫ fst _ _)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _ ≫ d.fwd ≫ snd _ _))
  bwd := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ d.bwd) (snd _ _ ≫ fst _ _) ≫
      c.bwd

/-- The lens of a composite of components is the composite of their lenses. -/
theorem lens_comp (c : SavingComponent X Y) (d : SavingComponent Y Z) :
    (c.comp d).lens = c.lens ≫ d.lens := by
  ext
  · simp [lens, comp, Lens.mk']
  · simp only [lens, comp, Lens.mk', Lens.comp_revMap]
    simp only [← Category.assoc]
    refine congrArg (· ≫ c.bwd) ?_
    ext
    · simp only [lift_fst, Category.assoc, lift_snd]
      simp only [← Category.assoc]
      refine congrArg (· ≫ d.bwd) ?_
      ext <;> simp
    · simp

/-- `toLens` sends the expression of a composite to the composite of the expressions. -/
theorem toLens_expression_comp (α α' α'' : UID) (c : SavingComponent X Y)
    (d : SavingComponent Y Z) :
    toLens.map ((c.comp d).expression α) = toLens.map (c.expression α' ≫ d.expression α'') := by
  rw [Functor.map_comp, toLens_expression, toLens_expression, toLens_expression, lens_comp]
  rfl

/-- The glue of a component is the forward value beside the backward value,
`(x, dy) ↦ (y, bwd (dy, m))` with `(y, m) = fwd x`. This is the backward pass that frameworks
run: the authors' "the output of the component (forward value, backwards value) truly is the
backwards algorithm we see in practice". -/
theorem glue_expression [BraidedCategory C] (α : UID) (c : SavingComponent X Y) :
    MultidirectionalCategory.glue (c.expression α) =
      CartesianMonoidalCategory.lift (fst X Y ≫ c.fwd ≫ fst Y c.saved)
        (CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ c.fwd ≫ snd Y c.saved) ≫ c.bwd) := by
  rw [MultidirectionalCategory.glue, expression, toOptic_normalExpression]
  change c.fwd ▷ Y ≫ (α_ Y c.saved Y).hom ≫ Y ◁ ((β_ c.saved Y).hom ≫ c.bwd) = _
  ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
    simp only [← Category.assoc]
    refine congrArg (· ≫ c.bwd) ?_
    ext <;> simp [braiding_hom_fst, braiding_hom_snd]

section Optic

variable [BraidedCategory C]

/-- The optic of a component, $\langle \mathrm{fwd} \mid \sigma ; \mathrm{bwd} \rangle_M$. The
braiding puts the saved value on the left of the reverse map, where `Optic.Rep` reads it. -/
def optic (c : SavingComponent X Y) : (⟨X, X⟩ : Optic C) ⟶ ⟨Y, Y⟩ :=
  Optic.mk' c.saved c.fwd ((β_ c.saved Y).hom ≫ c.bwd)

/-- $\Phi$ sends the expression of a component to its optic. -/
theorem toOptic_expression (α : UID) (c : SavingComponent X Y) :
    toOptic.map (c.expression α) = c.optic :=
  toOptic_normalExpression α c.saved c.fwd c.bwd

/-- $\Phi$ is functorial on components: the expression of a composite and the composite of
the expressions have the same image. -/
theorem toOptic_expression_comp (α α' α'' : UID) (c : SavingComponent X Y)
    (d : SavingComponent Y Z) :
    GlueCongruent toOptic ((c.comp d).expression α) (c.expression α' ≫ d.expression α'') :=
  congrArg Lens.toOptic.map (toLens_expression_comp α α' α'' c d)

/-- The optic of a composite of components is the composite of their optics. -/
theorem optic_comp (c : SavingComponent X Y) (d : SavingComponent Y Z) :
    (c.comp d).optic = c.optic ≫ d.optic := by
  rw [← toOptic_expression ⟨0⟩, toOptic_expression_comp ⟨0⟩ ⟨0⟩ ⟨0⟩, Functor.map_comp,
    toOptic_expression, toOptic_expression]
  rfl

end Optic

/-- The standard component of a lens `(f, f♯)`: it saves the input, `M = X`, with the forward
map $\Delta_X ; (f \otimes \mathrm{id}_X)$ and the backward map `(dy, x) ↦ f♯ (x, dy)`. -/
def inputSaving (f : X ⟶ Y) (fSharp : X ⊗ Y ⟶ X) : SavingComponent X Y where
  saved := X
  fwd := CartesianMonoidalCategory.lift f (𝟙 X)
  bwd := CartesianMonoidalCategory.lift (snd Y X) (fst Y X) ≫ fSharp

/-- The standard component of `f`, which saves the input and runs the reverse derivative. -/
def standard [ReverseDerivative C] (f : X ⟶ Y) : SavingComponent X Y :=
  inputSaving f (ReverseDerivative.R f)

/-- The expression of the standard component is $D_R(f)$. -/
theorem standard_expression [ReverseDerivative C] (α : UID) (f : X ⟶ Y) :
    (standard f).expression α = reverseDerivativeExpression α f := rfl

/-- The component that saves the value of a choice of residual: the forward map
$\Delta_X ; (f \otimes \mathrm{save})$ and the backward map `revMap`. -/
def ofResidualChoice {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (choice : ResidualChoice f fSharp) :
    SavingComponent X Y where
  saved := choice.residual
  fwd := CartesianMonoidalCategory.lift f choice.save
  bwd := choice.revMap

/-- The exp-like component, which saves its output: `M = Y`, the forward map `f ; Δ_Y` and
the backward map `r : Y ⊗ Y ⟶ X`, reading the cotangent and the saved output. For the
exponential `r` is multiplication. -/
def ofOutput (f : X ⟶ Y) (r : Y ⊗ Y ⟶ X) : SavingComponent X Y where
  saved := Y
  fwd := f ≫ CartesianMonoidalCategory.lift (𝟙 Y) (𝟙 Y)
  bwd := r

/-- The linear-like component, which saves nothing: `M = 𝟙`, the forward map `f ; ρ⁻¹` and
the backward map `ρ ; r`. For a linear layer `r` is the transpose. -/
def ofNothing (f : X ⟶ Y) (r : Y ⟶ X) : SavingComponent X Y where
  saved := 𝟙_ C
  fwd := f ≫ (ρ_ Y).inv
  bwd := (ρ_ Y).hom ≫ r

/-- The choice of residual of an exp-like map: if `f♯ (x, dy) = r (dy, f x)`, the output
suffices. The hypothesis is the abstract form of $\frac{d}{dx} e^x = e^x$. -/
def outputChoice {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (r : Y ⊗ Y ⟶ X)
    (h : fSharp = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    ResidualChoice f fSharp where
  residual := Y
  save := f
  revMap := r
  factor := h.symm

/-- The choice of residual of a linear-like map: if `f♯ (x, dy) = r dy`, nothing needs to be
saved. -/
def nothingChoice {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (r : Y ⟶ X)
    (h : fSharp = snd X Y ≫ r) : ResidualChoice f fSharp where
  residual := 𝟙_ C
  save := toUnit X
  revMap := (ρ_ Y).hom ≫ r
  factor := by
    rw [h, rightUnitor_hom, lift_fst_assoc]

/-- The exp-like component is the component of its choice of residual. -/
theorem ofOutput_eq {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (r : Y ⊗ Y ⟶ X)
    (h : fSharp = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    ofOutput f r = ofResidualChoice (outputChoice r h) := by
  simp only [ofOutput, ofResidualChoice, outputChoice, SavingComponent.mk.injEq, heq_eq_eq,
    true_and, and_true]
  ext <;> simp

/-- The linear-like component is the component of its choice of residual. -/
theorem ofNothing_eq {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (r : Y ⟶ X)
    (h : fSharp = snd X Y ≫ r) :
    ofNothing f r = ofResidualChoice (nothingChoice (f := f) r h) := by
  simp only [ofNothing, ofResidualChoice, nothingChoice, SavingComponent.mk.injEq, heq_eq_eq,
    true_and, and_true]
  ext
  simp

/-- The standard component is the component of the choice that saves the whole input. -/
def inputChoice (f : X ⟶ Y) (fSharp : X ⊗ Y ⟶ X) : ResidualChoice f fSharp where
  residual := X
  save := 𝟙 X
  revMap := CartesianMonoidalCategory.lift (snd Y X) (fst Y X) ≫ fSharp
  factor := by
    rw [← Category.assoc]
    conv_rhs => rw [← Category.id_comp fSharp]
    refine congrArg (· ≫ fSharp) ?_
    ext <;> simp

/-- The standard component is the component of `inputChoice`. -/
theorem inputSaving_eq (f : X ⟶ Y) (fSharp : X ⊗ Y ⟶ X) :
    inputSaving f fSharp = ofResidualChoice (inputChoice f fSharp) := rfl

end SavingComponent

/-- The cartesian law of the first step: copying and then applying `m` on one branch is
copying, applying the identity, and then `m`,
$\Delta_X ; (f \otimes m) = \Delta_X ; (f \otimes \mathrm{id}_X) ; (\mathrm{id}_Y \otimes m)$.
It holds for every `m`, since `C` is cartesian and every morphism of it is deterministic. -/
theorem cartesian_copy_save {X Y M : C} (f : X ⟶ Y) (m : X ⟶ M) :
    CartesianMonoidalCategory.lift f m = CartesianMonoidalCategory.lift f (𝟙 X) ≫ Y ◁ m := by
  rw [lift_whiskerLeft, Category.id_comp]

/-- The transfer move of the two-chain category: a morphism `m : P ⟶ M` that both chains share
may run on the forward chain before the transfer, or on the reverse chain after it, where it
is read as its opposite,
$((\mathrm{id}_Y \otimes m) \boxtimes \mathrm{id}^{\mathrm{op}}) ; (\mathrm{id} \otimes \tau(M))
; \rho \;\equiv\; (\mathrm{id} \boxtimes (\mathrm{id}_Z \otimes m)^{\mathrm{op}}) ;
(\mathrm{id} \otimes \tau(P)) ; \rho$.
The two expressions are congruent over $\Phi$ and are different morphisms of the free
construction, by `transferMove_twoChain_ne`. With `Y` and `Z` the unit it is (A3) of
the paper, `toOptic_transfer_sliding`, beside identities. The proof derives
it from the symbolic rule: the two sides are related by `TwoChainMoveCongruence.whiskered`, an
instance of the general move `VariantTransferMove` in context, and the closure is sound for
$\Phi$. -/
theorem transferMove_twoChain [BraidedCategory C] (α α' : UID) {Y Z P M : C} (m : P ⟶ M) :
    GlueCongruent toOptic (base (Y ◁ m) (𝟙 (Z ⊗ M)) ≫ whiskeredTransfer α Y Z M)
      (base (𝟙 (Y ⊗ P)) (Z ◁ m) ≫ whiskeredTransfer α' Y Z P) :=
  (TwoChainMoveCongruence.whiskered α α' m).glueCongruent

namespace SavingComponent

variable [BraidedCategory C] {X Y Z : C}

omit [BraidedCategory C] in
/-- The backward map of a choice of residual, read through the braiding of the reverse
chain: `f♯ (x, dy)` with the arguments exchanged is `revMap (dy, save x)`. -/
lemma reverse_factor {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X} (choice : ResidualChoice f fSharp) :
    CartesianMonoidalCategory.lift (snd Y X) (fst Y X) ≫ fSharp =
      Y ◁ choice.save ≫ choice.revMap := by
  refine (congrArg (fun k => CartesianMonoidalCategory.lift (snd Y X) (fst Y X) ≫ k)
    choice.factor).symm.trans ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ choice.revMap) ?_
  ext <;> simp

omit [BraidedCategory C] in
/-- The forward map of a component of a choice of residual, as the cartesian law
`cartesian_copy_save` rewrites it: the base morphism of the standard component, followed by
`save` on the right of the forward chain, before the transfer. -/
lemma ofResidualChoice_expression_eq (α : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (choice : ResidualChoice f fSharp) :
    (ofResidualChoice choice).expression α =
      base (CartesianMonoidalCategory.lift f (𝟙 X)) choice.revMap ≫
        (base (Y ◁ choice.save) (𝟙 (Y ⊗ choice.residual)) ≫
          whiskeredTransfer α Y Y choice.residual) := by
  rw [← Category.assoc, base_comp, Category.id_comp, ← cartesian_copy_save]
  rfl

omit [BraidedCategory C] in
/-- The standard component, with its backward map factored through a choice of residual by
`reverse_factor`: the same base morphism, followed by `save` on the right of the reverse chain,
before the transfer. -/
lemma inputSaving_expression_eq (α : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (choice : ResidualChoice f fSharp) :
    (inputSaving f fSharp).expression α =
      base (CartesianMonoidalCategory.lift f (𝟙 X)) choice.revMap ≫
        (base (𝟙 (Y ⊗ X)) (Y ◁ choice.save) ≫ whiskeredTransfer α Y Y X) := by
  rw [← Category.assoc, base_comp, Category.comp_id, ← reverse_factor]
  rfl

omit [BraidedCategory C] in
/-- The transfer rule covers the choice of the saved value. A component of a choice of
residual and the standard component, which saves the input, are related by the closure of the
transfer move, `TwoChainMoveCongruence` of `para/algebra/TransferMoveOptic.lean`, after one
equality of the cartesian category. The equality is `cartesian_copy_save`, inside
`ofResidualChoice_expression_eq`. The move is one instance of `TwoChainMove.sliding` beside an
identity, `TwoChainMoveCongruence.whiskered`, which moves `save` from the forward chain before
the transfer to the reverse chain, with a change of the slot from `α` to `α'`. -/
theorem ofResidualChoice_transferMoveCongruent (α α' : UID) {f : X ⟶ Y}
    {fSharp : X ⊗ Y ⟶ X} (choice : ResidualChoice f fSharp) :
    TwoChainMoveCongruence C ((ofResidualChoice choice).expression α)
      ((inputSaving f fSharp).expression α') := by
  rw [ofResidualChoice_expression_eq, inputSaving_expression_eq α' choice]
  exact (MonoidalCongruence.refl _).comp (TwoChainMoveCongruence.whiskered α α' choice.save)

omit [BraidedCategory C] in
/-- A component of a choice of residual for the reverse derivative is related to $D_R(f)$ by
the closure of the transfer move: the rule covers the reorderings of backpropagation. -/
theorem ofResidualChoice_transferMoveCongruent_reverseDerivative [ReverseDerivative C]
    (α α' : UID) {f : X ⟶ Y} (choice : ResidualChoice f (ReverseDerivative.R f)) :
    TwoChainMoveCongruence C ((ofResidualChoice choice).expression α)
      (reverseDerivativeExpression α' f) :=
  ofResidualChoice_transferMoveCongruent α α' choice

omit [BraidedCategory C] in
/-- The exp-like component, which saves its output, is related to $D_R(f)$ by the closure of
the transfer move. -/
theorem ofOutput_transferMoveCongruent [ReverseDerivative C] (α α' : UID) {f : X ⟶ Y}
    (r : Y ⊗ Y ⟶ X)
    (h : ReverseDerivative.R f = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    TwoChainMoveCongruence C ((ofOutput f r).expression α) (reverseDerivativeExpression α' f) := by
  rw [ofOutput_eq r h]
  exact ofResidualChoice_transferMoveCongruent α α' _

omit [BraidedCategory C] in
/-- The linear-like component, which saves nothing, is related to $D_R(f)$ by the closure of
the transfer move. -/
theorem ofNothing_transferMoveCongruent [ReverseDerivative C] (α α' : UID) {f : X ⟶ Y}
    (r : Y ⟶ X) (h : ReverseDerivative.R f = snd X Y ≫ r) :
    TwoChainMoveCongruence C ((ofNothing f r).expression α) (reverseDerivativeExpression α' f) := by
  rw [ofNothing_eq r h]
  exact ofResidualChoice_transferMoveCongruent α α' _

/-- Each component of a choice of residual is congruent over $\Phi$ to the standard
component, which saves the input. The proof follows the authors' sentence "By the rules of a
Cartesian category and the glue reorder, we can recover the standard Optic case": the
cartesian law `cartesian_copy_save` rewrites the forward base morphism, and the transfer move
`transferMove_twoChain` moves `save` from the forward chain to the reverse chain. -/
theorem glueCongruent_ofResidualChoice (α α' : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (choice : ResidualChoice f fSharp) :
    GlueCongruent toOptic ((ofResidualChoice choice).expression α)
      ((inputSaving f fSharp).expression α') :=
  (ofResidualChoice_transferMoveCongruent α α' choice).glueCongruent

/-- Congruent expressions have the same glue. -/
theorem glue_eq_of_glueCongruent {A B : MultidirectionalCategory C} {F G : A ⟶ B}
    (h : GlueCongruent toOptic F G) :
    MultidirectionalCategory.glue F = MultidirectionalCategory.glue G :=
  congrArg Optic.ev h

/-- A component of a choice of residual has the glue of the standard component. -/
theorem glue_ofResidualChoice (α α' : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (choice : ResidualChoice f fSharp) :
    MultidirectionalCategory.glue ((ofResidualChoice choice).expression α) =
      MultidirectionalCategory.glue ((inputSaving f fSharp).expression α') :=
  glue_eq_of_glueCongruent (glueCongruent_ofResidualChoice α α' choice)

/-- The exp-like component is congruent to the standard component. -/
theorem glueCongruent_ofOutput (α α' : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (r : Y ⊗ Y ⟶ X) (h : fSharp = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    GlueCongruent toOptic ((ofOutput f r).expression α)
      ((inputSaving f fSharp).expression α') := by
  rw [ofOutput_eq r h]
  exact glueCongruent_ofResidualChoice α α' _

/-- The linear-like component is congruent to the standard component. -/
theorem glueCongruent_ofNothing (α α' : UID) {f : X ⟶ Y} {fSharp : X ⊗ Y ⟶ X}
    (r : Y ⟶ X) (h : fSharp = snd X Y ≫ r) :
    GlueCongruent toOptic ((ofNothing f r).expression α)
      ((inputSaving f fSharp).expression α') := by
  rw [ofNothing_eq r h]
  exact glueCongruent_ofResidualChoice α α' _

section ReverseDerivative

variable [ReverseDerivative C]

/-- A component of a choice of residual for the reverse derivative is congruent to $D_R(f)$. -/
theorem glueCongruent_reverseDerivativeExpression (α α' : UID) {f : X ⟶ Y}
    (choice : ResidualChoice f (ReverseDerivative.R f)) :
    GlueCongruent toOptic ((ofResidualChoice choice).expression α)
      (reverseDerivativeExpression α' f) :=
  glueCongruent_ofResidualChoice α α' choice

/-- An exp-like map, whose reverse derivative reads the input only through the output,
`R[f] (x, dy) = r (dy, f x)`, has a component that saves its output and is congruent to
$D_R(f)$. -/
theorem ofOutput_glueCongruent (α α' : UID) {f : X ⟶ Y} (r : Y ⊗ Y ⟶ X)
    (h : ReverseDerivative.R f = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    GlueCongruent toOptic ((ofOutput f r).expression α) (reverseDerivativeExpression α' f) :=
  glueCongruent_ofOutput α α' r h

/-- A linear-like map, whose reverse derivative does not read the input,
`R[f] (x, dy) = r dy`, has a component that saves nothing and is congruent to $D_R(f)$. -/
theorem ofNothing_glueCongruent (α α' : UID) {f : X ⟶ Y} (r : Y ⟶ X)
    (h : ReverseDerivative.R f = snd X Y ≫ r) :
    GlueCongruent toOptic ((ofNothing f r).expression α) (reverseDerivativeExpression α' f) :=
  glueCongruent_ofNothing α α' r h

/-- A network of components with their own saved values glues to backpropagation: if `c` is
congruent to $D_R(f)$ and `d` to $D_R(g)$, the composite of their expressions is congruent to
$D_R(f ; g)$. The step is the chain rule after $\Phi$,
`toOptic_reverseDerivativeExpression_comp`. -/
theorem expression_comp_glueCongruent (α₁ α₂ α₃ α₄ α₅ : UID) {f : X ⟶ Y} {g : Y ⟶ Z}
    {c : SavingComponent X Y} {d : SavingComponent Y Z}
    (hc : GlueCongruent toOptic (c.expression α₁) (reverseDerivativeExpression α₂ f))
    (hd : GlueCongruent toOptic (d.expression α₃) (reverseDerivativeExpression α₄ g)) :
    GlueCongruent toOptic (c.expression α₁ ≫ d.expression α₃)
      (reverseDerivativeExpression α₅ (f ≫ g)) :=
  (hc.comp hd).trans (toOptic_reverseDerivativeExpression_comp α₂ α₄ α₅ f g).symm

/-- The composite component `c.comp d`, with saved value `M ⊗ N`, is congruent to
$D_R(f ; g)$ when `c` and `d` are congruent to $D_R(f)$ and $D_R(g)$. -/
theorem comp_glueCongruent (α α₁ α₂ α₃ α₄ α₅ : UID) {f : X ⟶ Y} {g : Y ⟶ Z}
    {c : SavingComponent X Y} {d : SavingComponent Y Z}
    (hc : GlueCongruent toOptic (c.expression α₁) (reverseDerivativeExpression α₂ f))
    (hd : GlueCongruent toOptic (d.expression α₃) (reverseDerivativeExpression α₄ g)) :
    GlueCongruent toOptic ((c.comp d).expression α) (reverseDerivativeExpression α₅ (f ≫ g)) :=
  (toOptic_expression_comp α α₁ α₃ c d).trans (expression_comp_glueCongruent α₁ α₂ α₃ α₄ α₅ hc hd)

end ReverseDerivative

end SavingComponent

section Types

open SavingComponent

/-- The transfer move is no equation of the free construction `MultidirectionalCategory C`:
the two expressions are different morphisms. The proof separates them by a functor, and does
not compute their cuts. The witness is over the category of types, with
`Bool` as the saved value, negation as the moved morphism and the unit beside it. The functor
`toLensWith chosenEndo` of `para/algebra/OpticNormalForm.lean` applies a non-natural
endomorphism to every transferred value, and so separates the two sides. -/
theorem transferMove_twoChain_ne (α : UID) :
    base (C := Type) (𝟙_ Type ◁ TypeCat.ofHom not) (𝟙 (𝟙_ Type ⊗ Bool)) ≫
        whiskeredTransfer α (𝟙_ Type) (𝟙_ Type) Bool ≠
      base (𝟙 (𝟙_ Type ⊗ Bool)) (𝟙_ Type ◁ TypeCat.ofHom not) ≫
        whiskeredTransfer α (𝟙_ Type) (𝟙_ Type) Bool := by
  intro h
  have hrev := congrArg (fun F => ((toLensWith chosenEndo).map F).revMap) h
  change ((toLensWith chosenEndo).map (normalExpression α Bool _ _)).revMap =
    ((toLensWith chosenEndo).map (normalExpression α Bool _ _)).revMap at hrev
  rw [toLensWith_normalExpression, toLensWith_normalExpression] at hrev
  have := congrArg (fun k : ((𝟙_ Type ⊗ Bool) ⊗ 𝟙_ Type : Type) ⟶ 𝟙_ Type ⊗ Bool =>
    (k ((PUnit.unit, true), PUnit.unit)).2) hrev
  change Classical.choice (⟨!true⟩ : Nonempty Bool) =
    !Classical.choice (⟨true⟩ : Nonempty Bool) at this
  generalize Classical.choice (⟨true⟩ : Nonempty Bool) = b at this
  cases b <;> simp at this

/-- The exp-like component and the standard component are different morphisms of the free
construction, although they are congruent. The proof separates them by a functor, and does not
compute their cuts. The witness is over the category of types, with negation as the map and
the saved value as the backward map. -/
theorem ofOutput_expression_ne_inputSaving (α α' : UID) :
    (ofOutput (C := Type) (TypeCat.ofHom not) (snd Bool Bool)).expression α ≠
      (inputSaving (TypeCat.ofHom not) (fst Bool Bool ≫ TypeCat.ofHom not)).expression α' := by
  intro h
  have hrev := congrArg (fun F => ((toLensWith chosenEndo).map F).revMap) h
  dsimp only [expression, ofOutput, inputSaving] at hrev
  rw [toLensWith_normalExpression, toLensWith_normalExpression] at hrev
  have := congrArg (fun k : (Bool ⊗ Bool : Type) ⟶ Bool => k (true, true)) hrev
  change Classical.choice (⟨!true⟩ : Nonempty Bool) =
    !Classical.choice (⟨true⟩ : Nonempty Bool) at this
  generalize Classical.choice (⟨true⟩ : Nonempty Bool) = b at this
  cases b <;> simp at this

end Types

end LeanNCD
