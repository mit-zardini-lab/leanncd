/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.OpticNormalForm
import para.processing.UNet
import para.algebra.StepNormalForm

/-!
# The U-Net as a multidirectional taped expression

*Models are Morphisms*, the paper, names the U-Net as a model
that reuses data in a last-in, first-out order, and the last paragraph of the appendix
"Optics, Lenses and Reverse Derivatives" of the paper says that composing
optics nests their residuals in that order. `para/processing/UNet.lean` states a level of a
U-Net as an optic. This file states the same level as a morphism of the free construction
`MultidirectionalCategory C` of the two-chain multidirectional taped category
$\mathcal{M}(\mathcal{C})$, and proves that $\Phi$ sends it to that optic.

A level `levelExpression S down up : X ⊠ Z^op ⟶ X' ⊠ Z'^op` runs the down path
`down : X ⟶ X' ⊗ S` on the forward chain and the up path `up : S ⊗ Z' ⟶ Z` on the reverse
chain. A transfer carries the skip connection `S` from the forward chain to the reverse
chain. `toOptic_levelExpression` proves that $\Phi$ sends the level to its optic.

The two chains of $\mathcal{M}(\mathcal{C})$ give no morphism that feeds the output of the
forward chain into the input of the reverse chain, except a transfer. The bottom of the U is
therefore a transfer. `bottleneckExpression α b`, which is
$(b \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(Z')$, runs the bottleneck on the forward
chain and transfers its output to the reverse chain. `bottleneckReverseExpression α b`, which
is $(\mathrm{id} \boxtimes b^{\mathrm{op}}) ; \tau(X')$, transfers the input of the
bottleneck and runs it on the reverse chain. The two have the same image under $\Phi$ by
(A3), and they differ in the free construction.

`UNet.Levels.unet` builds the U-Net by wrapping, as a morphism `X ⊠ Z^op ⟶ 𝟙 ⊠ 𝟙`. A U-Net
of no levels is the bottom of the U, and a U-Net with an outer level is that level followed
by the U-Net below it. The down paths form the forward chain, the up paths form the reverse
chain, and each skip connection is a transfer. The results are these.

- `UNet.Levels.toOptic_unet` and `UNet.Levels.toOptic_unet_cons`: $\Phi$ sends the U-Net to
  the composite of the level optics with the bottom of the U, whose residual is
  `(S₀ ⊗ (S₁ ⊗ (… ⊗ 𝟙))) ⊗ Z'` by `UNet.Levels.closedRep_residual`.
- `UNet.Levels.glue_unet`: the glue of the U-Net is `UNet.run`, the down paths in order, the
  bottleneck, and the up paths in the reverse order, each reading its own skip connection.
  `UNet.glue_unet_one_level` and `UNet.glue_unet_two_levels` write it out.
- `UNet.Levels.stepTransfers_unetSteps` and `UNet.Levels.schedulable_unetSteps`: the U-Net
  is a sequence of steps whose `n + 1` transfers all run from the forward chain to the
  reverse chain, and they have a schedule.

The last-in, first-out order of the skip connections is stated by `UNet.Levels.glue_unet`
and `UNet.glue_unet_two_levels`, whose glue runs the up paths in the reverse order of the
down paths, and by `UNet.Levels.toRep_revMap_cons` of `para/processing/UNet.lean`, whose
reverse map runs the inner levels before the outer up path. `UNet.before_of_lt` unfolds the
definition of `ChainBefore` in `para/processing/Schedule.lean` for the two chains. It holds
for any list of transfers, so it carries no fact about the U-Net.

the diagram library has no U-Net module.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MultidirectionalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A level of a U-Net as a multidirectional taped expression, with the skip connection
transferred under the slot `α`. The base morphism runs `down` on the forward chain and
`up` on the reverse chain. The reverse chain holds the skip connection to the right of
`Z'`, as the chainwise product places it, so the base morphism also exchanges the two
factors before `up`. The transfer then joins the skip connection of the two chains, and
the last base morphism removes the unit it leaves. -/
def levelExpression (α : UID) {X Z X' Z' : C} (S : C) (down : X ⟶ X' ⊗ S)
    (up : S ⊗ Z' ⟶ Z) : obj X Z ⟶ obj X' Z' :=
  base down ((β_ Z' S).hom ≫ up) ≫ (tensorObjIso X' Z' S S).inv ≫
    (obj X' Z' ◁ transfer α S) ≫ (tensorObjIso X' Z' (𝟙_ C) (𝟙_ C)).hom ≫
    base (ρ_ X').hom (ρ_ Z').inv

/-- A level of a U-Net is a normal form whose saved value is the skip connection `S`, on the
right of the down path and of the incoming value of the reverse chain, as the authors ruled on
2026-11-26 for every saved value. -/
theorem levelExpression_eq_normalExpression (α : UID) {X Z X' Z' : C} (S : C)
    (down : X ⟶ X' ⊗ S) (up : S ⊗ Z' ⟶ Z) :
    levelExpression α S down up = normalExpression α S down ((β_ Z' S).hom ≫ up) := rfl

/-- $\Phi$ sends a level of a U-Net to the optic `UNet.level S down up` of
`para/processing/UNet.lean`, whose residual is the skip connection. -/
theorem toOptic_levelExpression (α : UID) {X Z X' Z' : C} (S : C) (down : X ⟶ X' ⊗ S)
    (up : S ⊗ Z' ⟶ Z) :
    toOptic.map (levelExpression α S down up) = (UNet.level S down up).toHom := by
  have hcomp : toLens.map (levelExpression α S down up) =
      Lens.base down ((β_ Z' S).hom ≫ up) ≫
        Lens.tensorHom (𝟙 (⟨X', Z'⟩ : Lens C)) (Lens.transferLens S) ≫
        Lens.base (ρ_ X').hom (ρ_ Z').inv := by
    simp only [levelExpression, CategoryTheory.Functor.map_comp, toLens_base,
      toLens_tensorObjIso_hom, toLens_tensorObjIso_inv, toLens_whiskerLeft,
      toLens_transfer]
    erw [Category.id_comp, Category.id_comp]
    rfl
  change Lens.toOptic.map (toLens.map _) = _
  rw [hcomp]
  refine (Optic.Rep.toHom_eq_of_slide (A := ⟨X, Z⟩) (B := ⟨X', Z'⟩) (down ≫ snd X' S)
    _ _ _ _ ?_ ?_).symm
  · ext <;> simp [Lens.transferLens, CartesianMonoidalCategory.rightUnitor_hom]
  · simp only [Lens.comp_revMap, Lens.base_revMap,
      Lens.tensorHom_revMap, Lens.transferLens, Lens.base_fwdMap, Lens.id_revMap]
    rw [← lift_snd_fst]
    simp only [← Category.assoc]
    congr 1
    ext
    · simp [Lens.tensorHom, CartesianMonoidalCategory.rightUnitor_hom]
    · simp [Lens.tensorHom, CartesianMonoidalCategory.rightUnitor_hom]

/-- The image of two levels composed in $\mathcal{M}(\mathcal{C})$ is the composite of the
two optics, whose residual is the product of the two skip connections, the outer one
first. The skip connection saved last is loaded first. -/
theorem toOptic_levelExpression_comp (α₀ α₁ : UID) {X₀ Z₀ X₁ Z₁ X₂ Z₂ S₀ S₁ : C}
    (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀) (down₁ : X₁ ⟶ X₂ ⊗ S₁)
    (up₁ : S₁ ⊗ Z₂ ⟶ Z₁) :
    toOptic.map (levelExpression α₀ S₀ down₀ up₀ ≫ levelExpression α₁ S₁ down₁ up₁) =
      ((UNet.level S₀ down₀ up₀).comp (UNet.level S₁ down₁ up₁)).toHom := by
  rw [CategoryTheory.Functor.map_comp, toOptic_levelExpression, toOptic_levelExpression]
  rfl

/-- Closing two composed levels with a bottleneck `b` runs `down₀`, `down₁`, `b`, `up₁` and
`up₀`, in that order, as `UNet.run_two_levels` states. -/
theorem closeHom_levelExpression_comp (α₀ α₁ : UID) {X₀ Z₀ X₁ Z₁ X₂ Z₂ S₀ S₁ : C}
    (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀) (down₁ : X₁ ⟶ X₂ ⊗ S₁)
    (up₁ : S₁ ⊗ Z₂ ⟶ Z₁) (b : X₂ ⟶ Z₂) :
    UNet.closeHom
        (toOptic.map (levelExpression α₀ S₀ down₀ up₀ ≫ levelExpression α₁ S₁ down₁ up₁))
        b =
      down₀ ≫ (down₁ ≫ b ▷ S₁ ≫ (β_ Z₂ S₁).hom ≫ up₁) ▷ S₀ ≫ (β_ Z₁ S₀).hom ≫ up₀ := by
  rw [toOptic_levelExpression_comp]
  exact UNet.close_comp (UNet.level S₀ down₀ up₀) (UNet.level S₁ down₁ up₁) b

/-- The bottom of the U as a multidirectional taped expression
$(b \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(Z')$. The bottleneck `b : X' ⟶ Z'` runs on
the forward chain, and the transfer of the slot `α` carries its output to the reverse chain.
The forward chain of the U-Net turns into its reverse chain at this transfer. -/
def bottleneckExpression (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    obj X' Z' ⟶ obj (𝟙_ C) (𝟙_ C) :=
  base b (𝟙 Z') ≫ transfer α Z'

/-- The bottom of the U with the bottleneck on the reverse chain,
$(\mathrm{id} \boxtimes b^{\mathrm{op}}) ; \tau(X')$. The transfer carries the input of the
bottleneck, and the reverse chain runs `b`. -/
def bottleneckReverseExpression (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    obj X' Z' ⟶ obj (𝟙_ C) (𝟙_ C) :=
  base (𝟙 X') b ≫ transfer α X'

/-- $\Phi$ sends the bottom of the U to the optic `UNet.bottom b`, whose residual is the
output of the bottleneck. -/
theorem toOptic_bottleneckExpression (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    toOptic.map (bottleneckExpression α b) = (UNet.bottom b).toHom := by
  rw [bottleneckExpression, Functor.map_comp, toOptic_base, toOptic_transfer]
  exact (UNet.bottom_toHom b).symm

/-- The two placements of the bottleneck have the same image under $\Phi$. The equation is
the sliding of transfers, (A3) of the paper, which holds in the image of $\Phi$ and not in
the free construction. -/
theorem toOptic_bottleneckReverseExpression (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    toOptic.map (bottleneckReverseExpression α b) = toOptic.map (bottleneckExpression α b) :=
  (toOptic_transfer_sliding α b).symm

namespace UNet

/-- The levels of a U-Net as a multidirectional taped expression
`X ⊠ Z^op ⟶ X' ⊠ Z'^op`, the U-Net with the bottom of the U left open. The level at depth
`n` transfers its skip connection under the slot `slot n`. -/
def Levels.expression (slot : ℕ → UID) : {A B : Optic C} → Levels A B →
    (obj A.fwd A.rev ⟶ obj B.fwd B.rev)
  | _, _, .nil A => 𝟙 (obj A.fwd A.rev)
  | _, _, .cons outer inner =>
    levelExpression (slot 0) outer.residual outer.fwdMap outer.revMap ≫
      inner.expression (fun n => slot (n + 1))

/-- The U-Net of the levels `p` and the bottleneck `b` as a multidirectional taped
expression `X ⊠ Z^op ⟶ 𝟙 ⊠ 𝟙`, built by wrapping. A U-Net of no levels is the bottom of
the U, and a U-Net with an outer level is that level followed by the U-Net below it. The
down paths run on the forward chain, the up paths on the reverse chain, each skip
connection is a transfer, and the output of the bottleneck is the last transfer. -/
def Levels.unet (slot : ℕ → UID) : {A B : Optic C} → Levels A B → (B.fwd ⟶ B.rev) →
    (obj A.fwd A.rev ⟶ obj (𝟙_ C) (𝟙_ C))
  | _, _, .nil _, b => bottleneckExpression (slot 0) b
  | _, _, .cons outer inner, b =>
    levelExpression (slot 0) outer.residual outer.fwdMap outer.revMap ≫
      inner.unet (fun n => slot (n + 1)) b

/-- A U-Net of no levels is the bottom of the U. -/
lemma Levels.unet_nil (slot : ℕ → UID) (A : Optic C) (b : A.fwd ⟶ A.rev) :
    (Levels.nil A).unet slot b = bottleneckExpression (slot 0) b :=
  rfl

/-- A U-Net of depth `n + 1` wraps the U-Net of depth `n` in its outer level. -/
lemma Levels.unet_cons (slot : ℕ → UID) {A B D : Optic C} (outer : Optic.Rep A B)
    (inner : Levels B D) (b : D.fwd ⟶ D.rev) :
    (Levels.cons outer inner).unet slot b =
      levelExpression (slot 0) outer.residual outer.fwdMap outer.revMap ≫
        inner.unet (fun n => slot (n + 1)) b :=
  rfl

/-- The U-Net is its open levels followed by the bottom of the U. -/
theorem Levels.unet_eq_expression_comp (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) :
    p.unet slot b = p.expression slot ≫ bottleneckExpression (slot p.depth) b := by
  induction p generalizing slot with
  | nil A => exact (Category.id_comp _).symm
  | cons outer inner ih =>
    rw [Levels.unet_cons, ih, Levels.expression, Category.assoc]
    rfl

/-- $\Phi$ sends the open levels of a U-Net to the composite of their optics. -/
theorem Levels.toOptic_expression (slot : ℕ → UID) {A B : Optic C} (p : Levels A B) :
    toOptic.map (p.expression slot) = p.toRep.toHom := by
  induction p generalizing slot with
  | nil A => exact toOptic.map_id _
  | cons outer inner ih =>
    rw [Levels.expression, Functor.map_comp, toOptic_levelExpression, ih]
    rfl

/-- $\Phi$ sends the U-Net to the closed optic `p.closedRep b`, the composite of the level
optics followed by the bottom of the U. -/
theorem Levels.toOptic_unet (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) : toOptic.map (p.unet slot b) = (p.closedRep b).toHom := by
  induction p generalizing slot with
  | nil A =>
    rw [Levels.unet_nil, toOptic_bottleneckExpression]
    exact (Optic.Rep.id_comp (bottom b)).symm
  | cons outer inner ih =>
    rw [Levels.unet_cons, Functor.map_comp, toOptic_levelExpression, ih]
    exact (Optic.Rep.assoc outer inner.toRep (bottom b)).symm

/-- $\Phi$ is compositional on U-Nets: the image of a U-Net with an outer level is the optic
of that level followed by the image of the U-Net below it. -/
theorem Levels.toOptic_unet_cons (slot : ℕ → UID) {A B D : Optic C} (outer : Optic.Rep A B)
    (inner : Levels B D) (b : D.fwd ⟶ D.rev) :
    toOptic.map ((Levels.cons outer inner).unet slot b) =
      outer.toHom ≫ toOptic.map (inner.unet (fun n => slot (n + 1)) b) := by
  rw [Levels.unet_cons, Functor.map_comp, toOptic_levelExpression]
  rfl

/-- The glue of the U-Net is the U-Net run as a morphism of `C`, up to unitors: the down
paths in order, the bottleneck, and the up paths in the reverse order, each reading its own
skip connection. -/
theorem Levels.glue_unet (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) :
    glue (p.unet slot b) = (ρ_ A.fwd).hom ≫ run p b ≫ (λ_ A.rev).inv := by
  have h := ev_eq_closeHom (p.closedRep b).toHom
  rw [closeHom_toHom, Levels.close_closedRep] at h
  rw [glue, Levels.toOptic_unet]
  exact h

/-- The glue of a U-Net of one level. -/
theorem glue_unet_one_level (slot : ℕ → UID) {X₀ Z₀ X₁ Z₁ S₀ : C}
    (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀) (b : X₁ ⟶ Z₁) :
    glue ((Levels.cons (level S₀ down₀ up₀) (Levels.nil ⟨X₁, Z₁⟩)).unet slot b) =
      (ρ_ X₀).hom ≫ (down₀ ≫ b ▷ S₀ ≫ (β_ Z₁ S₀).hom ≫ up₀) ≫ (λ_ Z₀).inv := by
  rw [Levels.glue_unet, run_one_level]

/-- The glue of a U-Net of two levels runs `down₀`, `down₁`, the bottleneck `b`, `up₁` and
`up₀`, in that order. The skip connection `S₁` saved last is read first. -/
theorem glue_unet_two_levels (slot : ℕ → UID) {X₀ Z₀ X₁ Z₁ X₂ Z₂ S₀ S₁ : C}
    (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀)
    (down₁ : X₁ ⟶ X₂ ⊗ S₁) (up₁ : S₁ ⊗ Z₂ ⟶ Z₁) (b : X₂ ⟶ Z₂) :
    glue ((Levels.cons (level S₀ down₀ up₀) (Levels.cons (level S₁ down₁ up₁)
        (Levels.nil ⟨X₂, Z₂⟩))).unet slot b) =
      (ρ_ X₀).hom ≫
        (down₀ ≫ (down₁ ≫ b ▷ S₁ ≫ (β_ Z₂ S₁).hom ≫ up₁) ▷ S₀ ≫ (β_ Z₁ S₀).hom ≫ up₀) ≫
          (λ_ Z₀).inv := by
  rw [Levels.glue_unet, run_two_levels]

end UNet

section Schedule

open FreeDirectedTapedCategory Opposite

/-- The transfer $\tau(P)$ of the slot `α` as a generator of the two-chain category. -/
def twoChainTransfer (α : UID) (P : C) :
    (MultidirectionalData.twoChain C).Transfer (pair P P) (pair (𝟙_ C) (𝟙_ C)) :=
  MultidirectionalData.Transfer.mk (S := MultidirectionalData.twoChain C) α .forward .reverse
    P (op P) ⟨by decide, trivial, rfl⟩

/-- The steps of a level of a U-Net, followed by the steps `rest`: the base morphism of the
down path and the up path, the comparison of (A1), the transfer of the skip connection
beside the identity, the comparison of (A1) back, and the unitors. -/
def levelSteps (α : UID) {X Z X' Z' : C} (S : C) (down : X ⟶ X' ⊗ S) (up : S ⊗ Z' ⟶ Z)
    {Y : MultidirectionalCategory C} (rest : Steps (obj X' Z') Y) : Steps (obj X Z) Y :=
  .cons (.base (pairHom down ((β_ Z' S).hom ≫ up)))
    (.cons (X := obj (X' ⊗ S) (Z' ⊗ S)) (Y := obj X' Z' ⊗ obj S S)
      (.base (tensorPairInv X' Z' S S))
      (.cons (Y := obj X' Z' ⊗ obj (𝟙_ C) (𝟙_ C))
        (.transfer (.whiskerLeft (obj X' Z') (.transfer (twoChainTransfer α S))))
        (.cons (X := obj X' Z' ⊗ obj (𝟙_ C) (𝟙_ C)) (Y := obj (X' ⊗ 𝟙_ C) (Z' ⊗ 𝟙_ C))
          (.base (tensorPairHom X' Z' (𝟙_ C) (𝟙_ C)))
          (.cons (X := obj (X' ⊗ 𝟙_ C) (Z' ⊗ 𝟙_ C)) (.base (pairHom (ρ_ X').hom (ρ_ Z').inv))
            rest))))

/-- The steps of a level compose to the level followed by the composite of `rest`. -/
lemma levelSteps_hom (α : UID) {X Z X' Z' : C} (S : C) (down : X ⟶ X' ⊗ S)
    (up : S ⊗ Z' ⟶ Z) {Y : MultidirectionalCategory C} (rest : Steps (obj X' Z') Y) :
    (levelSteps α S down up rest).hom = levelExpression α S down up ≫ rest.hom := by
  simp only [levelExpression, Category.assoc]
  rfl

/-- The steps of the bottom of the U: the base morphism of the bottleneck and the transfer of
its output. -/
def bottleneckSteps (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    Steps (obj X' Z') (obj (𝟙_ C) (𝟙_ C)) :=
  .cons (.base (pairHom b (𝟙 Z'))) (.single (.transfer (.transfer (twoChainTransfer α Z'))))

omit [BraidedCategory C] in
/-- The steps of the bottom of the U compose to `bottleneckExpression α b`. -/
lemma bottleneckSteps_hom (α : UID) {X' Z' : C} (b : X' ⟶ Z') :
    (bottleneckSteps α b).hom = bottleneckExpression α b := by
  rw [bottleneckSteps, Steps.hom, Steps.hom_single]
  rfl

namespace UNet

/-- The steps of a U-Net, five to each level and two for the bottom of the U. -/
def Levels.unetSteps (slot : ℕ → UID) : {A B : Optic C} → Levels A B → (B.fwd ⟶ B.rev) →
    Steps (obj A.fwd A.rev) (obj (𝟙_ C) (𝟙_ C))
  | _, _, .nil _, b => bottleneckSteps (slot 0) b
  | _, _, .cons outer inner, b =>
    levelSteps (slot 0) outer.residual outer.fwdMap outer.revMap
      (inner.unetSteps (fun n => slot (n + 1)) b)

/-- The steps of a U-Net compose to the U-Net morphism `p.unet slot b`. -/
theorem Levels.unetSteps_hom (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) : (p.unetSteps slot b).hom = p.unet slot b := by
  induction p generalizing slot with
  | nil A => exact bottleneckSteps_hom _ b
  | cons outer inner ih =>
    rw [Levels.unetSteps, levelSteps_hom, ih]
    rfl

/-- The steps that hold a transfer in the steps of a U-Net of depth `n` whose first step is
the step `k`: the step `k + 2` of each level, and the step after the base morphism of the
bottleneck. -/
def transferPositions : ℕ → ℕ → List ℕ
  | 0, k => [k + 1]
  | n + 1, k => (k + 2) :: transferPositions n (k + 5)

/-- The transfer from the forward chain to the reverse chain at the step `k`. -/
def forwardToReverse (k : ℕ) : StepTransfer TwoChain := ⟨k, .forward, .reverse, by decide⟩

/-- The transfers of a U-Net of depth `n` are `n + 1` transfers from the forward chain to the
reverse chain: one skip connection to each level, the outermost first, and the output of the
bottleneck last. -/
theorem Levels.stepTransfers_unetSteps (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) (k : ℕ) :
    MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) k
        (p.unetSteps slot b) =
      (transferPositions p.depth k).map forwardToReverse := by
  induction p generalizing slot k with
  | nil A => rfl
  | cons outer inner ih =>
    change forwardToReverse (k + 2) :: MultidirectionalTaped.stepTransfers _ (k + 5)
      (inner.unetSteps (fun n => slot (n + 1)) b) = _
    rw [ih]
    rfl

/-- The transfers of the steps of a U-Net go down the preorder of the two chains and have a
schedule. -/
theorem Levels.schedulable_unetSteps (slot : ℕ → UID) {A B : Optic C} (p : Levels A B)
    (b : B.fwd ⟶ B.rev) :
    @Allowed TwoChain (MultidirectionalData.twoChain C).order
        (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0
          (p.unetSteps slot b)) ∧
      Schedulable TwoChain.direction
        (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0
          (p.unetSteps slot b)) :=
  ⟨MultidirectionalTaped.allowed_stepTransfers _ 0 _,
    MultidirectionalTaped.schedulable_stepTransfers _
      (MultidirectionalData.twoChain_ordered C) 0 _⟩

/-- Every sequence of steps of the U-Net morphism has a schedule, by
`MultidirectionalTaped.exists_schedulable_steps`. -/
theorem Levels.exists_schedulable_steps_unet (slot : ℕ → UID) {A B : Optic C}
    (p : Levels A B) (b : B.fwd ⟶ B.rev) :
    ∃ ss : Steps (obj A.fwd A.rev) (obj (𝟙_ C) (𝟙_ C)), ss.hom = p.unet slot b ∧
      @Allowed TwoChain (MultidirectionalData.twoChain C).order
        (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0 ss) ∧
      Schedulable TwoChain.direction
        (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0 ss) :=
  MultidirectionalTaped.exists_schedulable_steps _ (MultidirectionalData.twoChain_ordered C) _

/-- The order of the steps within each of the two chains, for any list of transfers `ts`.
For steps `k < k'`, the step `k` of the forward chain precedes its step `k'`, and the step
`k'` of the reverse chain precedes its step `k`. The statement unfolds the definition of
`ChainBefore` in `para/processing/Schedule.lean`. The last-in, first-out order of the skip
connections of a U-Net is stated by `UNet.Levels.glue_unet` and
`UNet.glue_unet_two_levels`. -/
theorem before_of_lt (ts : List (StepTransfer TwoChain)) {k k' : ℕ} (h : k < k') :
    Before TwoChain.direction ts (.forward, k) (.forward, k') ∧
      Before TwoChain.direction ts (.reverse, k') (.reverse, k) :=
  ⟨.chain _ _ _ h, .chain _ _ _ h⟩

end UNet

end Schedule

end LeanNCD
