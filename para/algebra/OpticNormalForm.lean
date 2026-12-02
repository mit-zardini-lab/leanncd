/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.OpticFunctor
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The normal form of a multidirectional taped expression

*Models are Morphisms*, the paper, appendix "Optics, Lenses and Reverse
Derivatives", states a normal form lemma. Under the assumptions (A1) to (A3), every morphism
$F : X \boxtimes W^{\mathrm{op}} \to Y \boxtimes Z^{\mathrm{op}}$ of the multidirectional
taped category $\mathcal{M}(\mathcal{C})$ is a base morphism followed by one transfer
$\tau(M)$ beside an identity. The residual $M$ collects the objects that $F$ transfers.

## The normal form computed from an expression

The main result is `toOptic_normalForm`. `normalForm α e` computes, from an expression `e`,
the expression $(l \boxtimes r^{\mathrm{op}}) ; (\mathrm{id}_{Y \boxtimes Z^{\mathrm{op}}}
\otimes \tau(M)) ; \rho$ with the saved value on the right of both chains, $l : X \to Y
\otimes M$ and $r : Z \otimes M \to W$, as the authors ruled on 2026-11-26
(the project notes, Copying and Saving in the Taped Category.md`).
`toOptic_normalForm` proves $\Phi(F) = \Phi(\mathrm{normalForm}(F))$ for the class $F$ of
`e`.

- `normalRep` computes, by recursion on an expression, its residual, its forward part and
  its reverse part. A base morphism has the unit as residual, a transfer $\tau(P)$ has the
  residual `P` and identity parts up to unitors, a composite has the composite optic
  `Optic.Rep.comp`, and a product has the product `Optic.Rep.tensor`.
- `toOptic_map_homOf` proves that $\Phi$ sends an expression to the class of its
  `normalRep`, so `normalRep_sound` follows: two related expressions have representatives
  that differ by sliding.
- `normalExpression α M l r` is the normal form with given saved value and parts, built
  from `whiskeredTransfer`, and `toOptic_normalExpression` computes its image under $\Phi$,
  $\langle l \mid \sigma_{M,Z} ; r \rangle_M$. The forward map passes unchanged. The optics
  of `para/data_structure/Optic.lean` read the saved value on the left of the reverse map,
  $M \otimes Z \to W$, as the paper's Definition "Optics" does, so the image inserts the
  braiding once, in the reverse map.
- `exists_normalExpression` states that every optic in the image of $\Phi$ is the image of
  some normal form. It says that the normal forms reach every optic of their type, which is
  weaker than `toOptic_normalForm`.

## The normal form lemma in the free construction

The free construction `MultidirectionalCategory C` has (A1) as a definition and does not
impose (A2) or (A3) as relations. The following results are about that free construction.

- `transferCount` is a functor out of $\mathcal{M}(\mathcal{C})$, given by the lift
  principle, that counts transfers. It sends the identity to `0` and every normal form to
  `1`, so `id_ne_normalExpression` shows that the identity has no normal form there. The
  same functor separates the two sides of (A2), in `transferMerge_ne_transfer` and
  `transfer_unit_ne_id`.
- `transfer_sliding_not_derivable` separates the two sides of (A3) over the category of
  types, with `Bool` as the residual. A functor into lenses sends the transfer of `P` to a
  lens whose reverse map applies an endomorphism of `P` that is not natural.
- `glue_comp_ne_comp_glue` proves that glue does not preserve composition, over the
  category of types, for two endomorphisms of $\mathrm{Bool} \boxtimes
  \mathrm{Bool}^{\mathrm{op}}$ whose glues are composable.

the diagram library has no counterpart. `para/processing/backprop.py` writes each backward pass in normal
form directly, with its residual dropped to a tape.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe v u

namespace Optic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The product of two optic representatives,
$\langle l \mid r \rangle_M \otimes \langle l' \mid r' \rangle_{M'} = \langle (l \otimes l') ;
\mu \mid \mu ; (r \otimes r') \rangle_{M \otimes M'}$, where $\mu$ is Mathlib's `tensorμ`,
which exchanges the two middle factors with the braiding. The paper uses this product in the
proof of the normal form lemma, "a product of normal forms is a normal form", without
writing it. -/
def Rep.tensor {A B A' B' : Optic C} (F : Rep A B) (G : Rep A' B') :
    Rep ⟨A.fwd ⊗ A'.fwd, A.rev ⊗ A'.rev⟩ ⟨B.fwd ⊗ B'.fwd, B.rev ⊗ B'.rev⟩ where
  residual := F.residual ⊗ G.residual
  fwdMap := (F.fwdMap ⊗ₘ G.fwdMap) ≫ tensorμ _ _ _ _
  revMap := tensorμ _ _ _ _ ≫ (F.revMap ⊗ₘ G.revMap)

end Optic

/-- The monoidal category with one object whose morphisms are the natural numbers, composed
and multiplied by addition. A functor into it counts. -/
inductive TransferCount
  | star

namespace TransferCount

instance : Category TransferCount where
  Hom _ _ := ℕ
  id _ := (0 : ℕ)
  comp f g := Nat.add f g
  id_comp f := Nat.zero_add f
  comp_id f := Nat.add_zero f
  assoc f g h := Nat.add_assoc f g h

/-- Composition is addition. -/
lemma comp_eq {X Y Z : TransferCount} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = Nat.add f g := rfl

/-- The identity is zero. -/
lemma id_eq (X : TransferCount) : 𝟙 X = (0 : ℕ) := rfl

/-- The isomorphism whose two morphisms are zero. -/
def zeroIso (X Y : TransferCount) : X ≅ Y := ⟨(0 : ℕ), (0 : ℕ), rfl, rfl⟩

instance : MonoidalCategoryStruct TransferCount where
  tensorObj _ _ := star
  tensorHom f g := Nat.add f g
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorUnit := star
  associator _ _ _ := zeroIso _ _
  leftUnitor _ := zeroIso _ _
  rightUnitor _ := zeroIso _ _

/-- The product of morphisms is addition. -/
lemma tensorHom_eq {X Y X' Y' : TransferCount} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = Nat.add f g := rfl

/-- `TransferCount` is a monoidal category. Every law is an equation of sums of natural
numbers. -/
instance : MonoidalCategory TransferCount :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ g => Nat.zero_add (g : ℕ))
    (tensorHom_id := fun f _ => Nat.add_zero (f : ℕ))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      Nat.add_add_add_comm (f₁ : ℕ) (f₂ : ℕ) (g₁ : ℕ) (g₂ : ℕ))
    (associator_naturality := fun f₁ f₂ f₃ =>
      (Nat.add_assoc f₁ f₂ f₃).trans (Nat.zero_add _).symm)
    (leftUnitor_naturality := fun _ => rfl)
    (rightUnitor_naturality := fun f => (Nat.zero_add f).symm)
    (pentagon := fun _ _ _ _ => rfl)
    (triangle := fun _ _ => rfl)

end TransferCount

namespace MultidirectionalCategory

open FreeDirectedTapedCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The functor that sends every family of morphisms to zero. -/
def countBase : (∀ i, (MultidirectionalData.twoChain C).Chain i) ⥤ TransferCount where
  obj _ := .star
  map _ := (0 : ℕ)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `countBase` is strict monoidal. -/
instance countBase_monoidal : (countBase (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => rfl
      left_unitality := fun _ => rfl
      right_unitality := fun _ => rfl }

/-- The functor $\mathcal{M}(\mathcal{C}) \to$ `TransferCount` that counts the transfers of
an expression, given by the lift principle `FreeDirectedTapedCategory.lift`. It sends base
morphisms to zero and each transfer to one. -/
def transferCount : MultidirectionalCategory C ⥤ TransferCount :=
  FreeDirectedTapedCategory.lift countBase (fun _ => (1 : ℕ))

/-- `transferCount` sends a transfer to one. -/
lemma transferCount_map_transfer (α : UID) (P : C) :
    transferCount.map (transfer α P) = (1 : ℕ) := rfl

/-- `transferCount` sends a base morphism to zero. -/
lemma transferCount_map_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    transferCount.map (base f g) = (0 : ℕ) := rfl

/-- `transferCount` adds the counts of the two factors of a product. -/
lemma transferCount_map_tensorHom {A B A' B' : MultidirectionalCategory C} (F : A ⟶ B)
    (G : A' ⟶ B') :
    transferCount.map (F ⊗ₘ G) =
      Nat.add (transferCount.map F) (transferCount.map G) := by
  refine (FreeDirectedTapedCategory.lift_map_tensorHom countBase _ F G).trans ?_
  exact Nat.zero_add _

/-- The transfer $\tau(M)$ to the right of $Y \boxtimes Z^{\mathrm{op}}$, as a morphism
$(Y \otimes M) \boxtimes (Z \otimes M)^{\mathrm{op}} \to Y \boxtimes Z^{\mathrm{op}}$. The
comparison `tensorObjIso` of (A1) splits the domain into $(Y \boxtimes Z^{\mathrm{op}})
\otimes (M \boxtimes M^{\mathrm{op}})$, the transfer runs beside the identity, and the right
unitor $\rho$ removes the unit it leaves. The saved value `M` is on the right of both chains,
where the chainwise product places it. -/
def whiskeredTransfer (α : UID) (Y Z M : C) : obj (Y ⊗ M) (Z ⊗ M) ⟶ obj Y Z :=
  (tensorObjIso Y Z M M).inv ≫ (obj Y Z ◁ transfer α M) ≫
    (tensorObjIso Y Z (𝟙_ C) (𝟙_ C)).hom ≫ base (ρ_ Y).hom (ρ_ Z).inv

/-- The normal form of the paper's lemma, with the saved value on the right of both chains,
$(l \boxtimes r^{\mathrm{op}}) ; (\mathrm{id}_{Y \boxtimes Z^{\mathrm{op}}} \otimes \tau(M)) ;
\rho : X \boxtimes W^{\mathrm{op}} \to Y \boxtimes Z^{\mathrm{op}}$, for $l : X \to Y
\otimes M$ and $r : Z \otimes M \to W$. The authors ruled on 2026-11-26 that the saved value
sits on the right of the forward map. The reverse chain then holds it on the right as well,
since $(Y \boxtimes Z^{\mathrm{op}}) \otimes (M \boxtimes M^{\mathrm{op}}) = (Y \otimes M)
\boxtimes (Z \otimes M)^{\mathrm{op}}$. The paper's lemma, the paper, writes
the transfer to the right with $r : M \otimes Z \to W$, which needs the symmetry on the
reverse chain. -/
def normalExpression (α : UID) {X W Y Z : C} (M : C) (l : X ⟶ Y ⊗ M) (r : Z ⊗ M ⟶ W) :
    obj X W ⟶ obj Y Z :=
  base l r ≫ whiskeredTransfer α Y Z M

/-- Every normal form has one transfer. -/
lemma transferCount_map_normalExpression (α : UID) {X W Y Z : C} (M : C) (l : X ⟶ Y ⊗ M)
    (r : Z ⊗ M ⟶ W) : transferCount.map (normalExpression α M l r) = (1 : ℕ) := rfl

/-- The normal form lemma of the paper fails in the free construction
`MultidirectionalCategory C`, where (A2) and (A3) of the paper are not
imposed. The identity of $X \boxtimes W^{\mathrm{op}}$ is no normal form there, since it has
no transfer and every normal form has one. The lemma needs (A2), whose equation
$\tau(\mathbf{1}) = \mathrm{id}$ is no relation of the free construction. -/
theorem id_ne_normalExpression (α : UID) {X W : C} (M : C) (l : X ⟶ X ⊗ M)
    (r : W ⊗ M ⟶ W) : 𝟙 (obj X W) ≠ normalExpression α M l r := fun h =>
  Nat.zero_ne_one ((transferCount.map_id (obj X W)).symm.trans
    ((congrArg transferCount.map h).trans (transferCount_map_normalExpression α M l r)))

/-- The first half of (A2), "Transfers merge", of the paper does not hold
in the free construction `MultidirectionalCategory C`, where (A2) and (A3) are not imposed.
Two transfers side by side differ there from one transfer of the product, since the first
has two transfers. -/
theorem transferMerge_ne_transfer (α α' α'' : UID) (P P' : C) :
    transferMerge α α' P P' ≠ transfer α'' (P ⊗ P') := fun h =>
  (by decide : (2 : ℕ) ≠ 1) (congrArg transferCount.map h)

/-- The second half of (A2), "Transfers merge", of the paper,
$\tau(\mathbf{1}) = \mathrm{id}$, does not hold in the free construction
`MultidirectionalCategory C`, where (A2) and (A3) are not imposed. -/
theorem transfer_unit_ne_id (α : UID) : transfer α (𝟙_ C) ≠ 𝟙 (obj (𝟙_ C) (𝟙_ C)) :=
  fun h => Nat.one_ne_zero (congrArg transferCount.map h)

end Monoidal

end MultidirectionalCategory

namespace MultidirectionalCategory

open FreeDirectedTapedCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The optic representative of a transfer: the residual `P`, the forward map
$\lambda^{-1} : P \to \mathbf{1} \otimes P$ and the reverse map $\rho : P \otimes \mathbf{1}
\to P$. The only transfers of $\mathcal{M}(\mathcal{C})$ run from the forward chain to the
reverse chain. -/
def transferRep : ∀ {X Y : Family C}, (MultidirectionalData.twoChain C).Transfer X Y →
    Optic.Rep (toOptic.obj (⟨X⟩ : MultidirectionalCategory C)) (toOptic.obj ⟨Y⟩)
  | _, _, .mk _ .forward .reverse P _ h => ⟨P, (λ_ P).inv, (ρ_ P).hom ≫ eqToHom h.2.2⟩
  | _, _, .mk _ .forward .forward _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .reverse _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .forward _ _ h => False.elim (TwoChain.not_reverse_le_forward h.2.1)

/-- The residual, forward part and reverse part of an expression, computed by recursion. A
base morphism $f \boxtimes g^{\mathrm{op}}$ has the unit as residual and the parts `f` and
`g` up to unitors. A transfer $\tau(P)$ has the residual `P`. A composite has the composite
optic, whose residual $M \otimes N$ the forward map produces through the braiding, as
`Optic.Rep.comp` places it. A product has the product `Optic.Rep.tensor`. The residual is
therefore the product of the transferred objects, with units. -/
def normalRep : ∀ {A B : MultidirectionalCategory C}, Expression A B →
    Optic.Rep (toOptic.obj A) (toOptic.obj B)
  | _, _, .base f => ⟨𝟙_ C, fwdHom f ≫ (ρ_ _).inv, (λ_ _).hom ≫ revHom f⟩
  | _, _, .transfer t => transferRep t
  | _, _, .comp f g => (normalRep f).comp (normalRep g)
  | _, _, .tensor f g => (normalRep f).tensor (normalRep g)

/-- The lens of a composite of optic representatives is the composite of their lenses. -/
lemma _root_.LeanNCD.Optic.Rep.toLens_comp {A B D : Optic C} (F : Optic.Rep A B)
    (G : Optic.Rep B D) : (F.comp G).toLens = F.toLens ≫ G.toLens := by
  have e₁ : Lens.toOptic.map F.toLens = F.toHom :=
    Optic.toOptic_toLens (A := (⟨A.fwd, A.rev⟩ : Lens C)) (B := ⟨B.fwd, B.rev⟩) F.toHom
  have e₂ : Lens.toOptic.map G.toLens = G.toHom :=
    Optic.toOptic_toLens (A := (⟨B.fwd, B.rev⟩ : Lens C)) (B := ⟨D.fwd, D.rev⟩) G.toHom
  have h := Optic.toLens_toOptic (F.toLens ≫ G.toLens)
  rw [Functor.map_comp] at h
  erw [e₁, e₂] at h
  exact h

/-- The lens of a product of optic representatives is the product of their lenses. -/
lemma _root_.LeanNCD.Optic.Rep.toLens_tensor {A B A' B' : Optic C} (F : Optic.Rep A B)
    (G : Optic.Rep A' B') : (F.tensor G).toLens = F.toLens ⊗ₘ G.toLens := by
  ext <;> simp [Optic.Rep.tensor, Optic.Rep.toLens, tensorμ_fst, tensorμ_snd] <;>
    repeat' (first | (ext <;> simp) | (simp only [← Category.assoc]; congr 1))

/-- `toLens` sends an expression to the lens of `normalRep`. -/
theorem toLens_map_homOf {A B : MultidirectionalCategory C} (e : Expression A B) :
    toLens.map (homOf e) = (normalRep e).toLens := by
  induction e with
  | base f =>
    change Lens.base (fwdHom f) (revHom f) = _
    ext <;> simp [normalRep, Optic.Rep.toLens, toOptic, Lens.toOptic, toLens,
      whiskerRight_toUnit_comp_leftUnitor_hom_assoc]
  | transfer t =>
    obtain ⟨α, s, t, P, Q, h⟩ := t
    cases s <;> cases t
    · exact absurd rfl h.1
    · obtain ⟨_, _, hPQ⟩ := h
      change C at P
      change Cᵒᵖ at Q
      obtain rfl : Q = op P := Opposite.unop_injective hPQ.symm
      change Lens.mk' (C := C) (X := P) (W := P) (Y := 𝟙_ C) (Z := 𝟙_ C) (toUnit P)
          (fst P (𝟙_ C) ≫ eqToHom rfl) =
        Optic.Rep.toLens (A := ⟨P, P⟩) (B := ⟨𝟙_ C, 𝟙_ C⟩) ⟨P, (λ_ P).inv, (ρ_ P).hom ≫ eqToHom rfl⟩
      ext
      simp [Optic.Rep.toLens, Lens.mk', rightUnitor_hom]
    · exact False.elim (TwoChain.not_reverse_le_forward h.2.1)
    · exact absurd rfl h.1
  | comp f g ihf ihg =>
    exact (toLens.map_comp (homOf f) (homOf g)).trans
      ((congrArg₂ (· ≫ ·) ihf ihg).trans (Optic.Rep.toLens_comp _ _).symm)
  | tensor f g ihf ihg =>
    change toLens.map (homOf f ⊗ₘ homOf g) = _
    rw [toLens_tensorHom, ihf, ihg]
    exact (Optic.Rep.toLens_tensor _ _).symm

/-- The normal form lemma in the image of $\Phi$: $\Phi$ sends an expression to the optic
$\langle F^{\rightarrow} \mid F^{\leftarrow} \rangle_M$ that `normalRep` computes from it. -/
theorem toOptic_map_homOf {A B : MultidirectionalCategory C} (e : Expression A B) :
    toOptic.map (homOf e) = (normalRep e).toHom := by
  change Lens.toOptic.map (toLens.map (homOf e)) = _
  rw [toLens_map_homOf]
  exact Optic.toOptic_toLens (A := toLens.obj A) (B := toLens.obj B) (normalRep e).toHom

/-- `normalRep` respects the relations of $\mathcal{M}(\mathcal{C})$ up to the sliding
relation of optics. -/
theorem normalRep_sound {A B : MultidirectionalCategory C} {e e' : Expression A B}
    (h : HomEquiv e e') : (normalRep e).toHom = (normalRep e').toHom := by
  rw [← toOptic_map_homOf, ← toOptic_map_homOf]
  exact congrArg toOptic.map (Quotient.sound h)

/-- Every morphism of $\mathcal{M}(\mathcal{C})$ is the class of an expression whose image
under $\Phi$ is the class of its `normalRep`. -/
theorem exists_toOptic_map_eq_normalRep {A B : MultidirectionalCategory C} (F : A ⟶ B) :
    ∃ e : Expression A B, homOf e = F ∧ toOptic.map F = (normalRep e).toHom := by
  induction F using Quotient.inductionOn with
  | h e => exact ⟨e, rfl, toOptic_map_homOf e⟩

/-- The expression of the base morphism $f \boxtimes g^{\mathrm{op}}$. -/
def baseExpression {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) : Expression (obj X W) (obj Y Z) :=
  .base (pairHom f g)

omit [BraidedCategory C] in
/-- The class of `baseExpression f g` is `base f g`. -/
lemma homOf_baseExpression {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    homOf (baseExpression f g) = base f g := rfl

/-- A base morphism is in normal form with the unit as residual. -/
lemma normalRep_baseExpression {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    normalRep (baseExpression f g) =
      (⟨𝟙_ C, f ≫ (ρ_ Y).inv, (λ_ Z).hom ≫ g⟩ : Optic.Rep ⟨X, W⟩ ⟨Y, Z⟩) := rfl

/-- The expression of the transfer $\tau(P)$ of the slot `α`. -/
def transferExpression (α : UID) (P : C) : Expression (obj P P) (obj (𝟙_ C) (𝟙_ C)) :=
  .transfer (MultidirectionalData.Transfer.mk (S := MultidirectionalData.twoChain C) α
    TwoChain.forward TwoChain.reverse (P : C) (op P : Cᵒᵖ) ⟨by decide, trivial, rfl⟩)

omit [BraidedCategory C] in
/-- The class of `transferExpression α P` is `transfer α P`. -/
lemma homOf_transferExpression (α : UID) (P : C) :
    homOf (transferExpression α P) = transfer α P := rfl

/-- A transfer $\tau(P)$ is in normal form with residual `P` and identity parts up to
unitors, the representative of `Optic.transfer P`. -/
lemma normalRep_transferExpression (α : UID) (P : C) :
    normalRep (transferExpression α P) =
      (⟨P, (λ_ P).inv, (ρ_ P).hom⟩ : Optic.Rep ⟨P, P⟩ ⟨𝟙_ C, 𝟙_ C⟩) := by
  change (⟨P, (λ_ P).inv, (ρ_ P).hom ≫ eqToHom rfl⟩ : Optic.Rep ⟨P, P⟩ ⟨𝟙_ C, 𝟙_ C⟩) = _
  rw [eqToHom_refl, Category.comp_id]

/-- The normal form of a composite is the composite of optics, as the paper's proof of the
lemma computes it, with the braiding that orders the residual. -/
lemma normalRep_comp {A B D : MultidirectionalCategory C} (e : Expression A B)
    (e' : Expression B D) : normalRep (e.comp e') = (normalRep e).comp (normalRep e') := rfl

/-- $\Phi$ sends a composite to the optic composite of the two normal forms. -/
theorem toOptic_map_comp_homOf {A B D : MultidirectionalCategory C} (e : Expression A B)
    (e' : Expression B D) :
    toOptic.map (homOf e ≫ homOf e') = ((normalRep e).comp (normalRep e')).toHom :=
  toOptic_map_homOf (e.comp e')

/-- The normal form of a product is the product of the normal forms. -/
lemma normalRep_tensor {A B A' B' : MultidirectionalCategory C} (e : Expression A B)
    (e' : Expression A' B') :
    normalRep (e.tensor e') = (normalRep e).tensor (normalRep e') := rfl

omit [BraidedCategory C] in
/-- `toLens` sends the transfer to the right of $Y \boxtimes Z^{\mathrm{op}}$ to the identity
lens beside `Lens.transferLens M`, followed by the right unitor. -/
lemma toLens_whiskeredTransfer (α : UID) (Y Z M : C) :
    toLens.map (whiskeredTransfer α Y Z M) =
      Lens.tensorHom (𝟙 (⟨Y, Z⟩ : Lens C)) (Lens.transferLens M) ≫
        Lens.base (ρ_ Y).hom (ρ_ Z).inv := by
  simp only [whiskeredTransfer, CategoryTheory.Functor.map_comp, toLens_base,
    toLens_tensorObjIso_hom, toLens_tensorObjIso_inv, toLens_whiskerLeft, toLens_transfer]
  erw [Category.id_comp, Category.id_comp]
  rfl

omit [BraidedCategory C] in
/-- The lens of a normal form $(l \boxtimes r^{\mathrm{op}}) ; (\mathrm{id} \otimes \tau(M)) ;
\rho$ has the forward map $l ; \pi_1$ and the reverse map $(x, z) \mapsto r(z, (l\,x)_2)$:
the reverse chain reads the incoming value and then the saved value. -/
theorem toLens_normalExpression (α : UID) {X W Y Z : C} (M : C) (l : X ⟶ Y ⊗ M)
    (r : Z ⊗ M ⟶ W) :
    toLens.map (normalExpression α M l r) =
      Lens.mk' (l ≫ fst Y M) (lift (snd X Z) (fst X Z ≫ l ≫ snd Y M) ≫ r) := by
  have hcomp : toLens.map (normalExpression α M l r) =
      Lens.base l r ≫ Lens.tensorHom (𝟙 (⟨Y, Z⟩ : Lens C)) (Lens.transferLens M) ≫
        Lens.base (ρ_ Y).hom (ρ_ Z).inv := by
    rw [normalExpression, Functor.map_comp, toLens_whiskeredTransfer, toLens_base]
    rfl
  rw [hcomp]
  ext
  · simp [Lens.transferLens, Lens.mk', Lens.tensorHom, rightUnitor_hom]
  · simp only [Lens.comp_revMap, Lens.base_revMap, Lens.base_fwdMap, Lens.mk', lift_snd_assoc]
    congr 1
    ext <;> simp [Lens.tensorHom, Lens.transferLens]

/-- $\Phi$ sends a normal form to the optic $\langle l \mid \sigma_{M,Z} ; r \rangle_M$. The
forward maps agree, since both hold the saved value on the right. The braiding
$\sigma_{M,Z}$ moves the saved value from the right of the incoming value, where the
chainwise product places it, to the left, where `Optic.Rep` reads it. -/
theorem toOptic_normalExpression (α : UID) {X W Y Z : C} (M : C) (l : X ⟶ Y ⊗ M)
    (r : Z ⊗ M ⟶ W) :
    toOptic.map (normalExpression α M l r) = Optic.mk' M l ((β_ M Z).hom ≫ r) := by
  change Lens.toOptic.map (toLens.map _) = _
  rw [toLens_normalExpression]
  refine (Optic.mk'_eq_of_slide (l ≫ snd Y M) _ _ _ _ ?_ ?_).symm
  · ext <;> simp [Lens.mk']
  · change lift (snd X Z) (fst X Z ≫ l ≫ snd Y M) ≫ r = (l ≫ snd Y M) ▷ Z ≫ (β_ M Z).hom ≫ r
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ r) ?_
    ext <;> simp [braiding_hom_fst, braiding_hom_snd]

/-- The syntactic normal form of an expression, read off `normalRep`. The reverse map of
`normalRep` reads the saved value on the left, as `Optic.Rep` does, so the braiding
$\sigma_{Z,M}$ puts it on the right. -/
def normalForm (α : UID) {X W Y Z : C} (e : Expression (obj X W) (obj Y Z)) :
    obj X W ⟶ obj Y Z :=
  normalExpression α (normalRep e).residual (normalRep e).fwdMap
    ((β_ Z (normalRep e).residual).hom ≫ (normalRep e).revMap)

/-- The syntactic normal form lemma after $\Phi$: $\Phi(F) = \Phi(\mathrm{normalForm}(F))$,
where the normal form is computed from the expression `e` of `F` by `normalRep`. It is the
normal form lemma of the paper in the image of $\Phi$. -/
theorem toOptic_normalForm (α : UID) {X W Y Z : C} (e : Expression (obj X W) (obj Y Z)) :
    toOptic.map (homOf e) = toOptic.map (normalForm α e) := by
  refine (toOptic_map_homOf e).trans ((toOptic_normalExpression α _ _ _).trans ?_).symm
  have hβ : (β_ (normalRep e).residual Z).hom ≫ (β_ Z (normalRep e).residual).hom = 𝟙 _ := by
    ext <;> simp
  erw [reassoc_of% hβ]
  rfl

/-- Every optic $\Phi(F)$ is the image of some normal form
$(l \boxtimes r^{\mathrm{op}}) ; (\mathrm{id} \otimes \tau(M)) ; \rho$. The statement says
nothing particular about `F`. Every optic has a representative $\langle l \mid r' \rangle_M$,
and `toOptic_normalExpression` reaches it from the normal form with $r = \sigma_{Z,M} ; r'$,
so the statement says that the normal forms of a given type are onto the optics of that
type. `toOptic_normalForm` is the stronger statement, with the normal form computed from an
expression of `F`. -/
theorem exists_normalExpression (α : UID) {X W Y Z : C} (F : obj X W ⟶ obj Y Z) :
    ∃ (M : C) (l : X ⟶ Y ⊗ M) (r : Z ⊗ M ⟶ W),
      toOptic.map F = toOptic.map (normalExpression α M l r) := by
  induction F using Quotient.inductionOn with
  | h e => exact ⟨_, _, _, toOptic_normalForm α e⟩

/-- The image of a transfer under `toLensWith c`: the lens of $\tau(P)$ whose reverse map
applies `c P` to the saved value. With `c` the identities it is `transferImage`. -/
def transferImageWith (c : ∀ P : C, P ⟶ P) : ∀ {X Y : Family C},
    (MultidirectionalData.twoChain C).Transfer X Y → (baseLens.obj X ⟶ baseLens.obj Y)
  | _, _, .mk _ .forward .reverse P Q h =>
    Lens.mk' (C := C) (X := P) (W := unop Q) (Y := 𝟙_ C) (Z := 𝟙_ C) (toUnit _)
      (fst _ _ ≫ c P ≫ eqToHom h.2.2)
  | _, _, .mk _ .forward .forward _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .reverse _ _ h => absurd rfl h.1
  | _, _, .mk _ .reverse .forward _ _ h => False.elim (TwoChain.not_reverse_le_forward h.2.1)

/-- The functor $\mathcal{M}(\mathcal{C}) \to \mathrm{Lens}(\mathcal{C})$ given by the lift
principle from `baseLens` and `transferImageWith c`. -/
def toLensWith (c : ∀ P : C, P ⟶ P) : MultidirectionalCategory C ⥤ Lens C :=
  FreeDirectedTapedCategory.lift baseLens (transferImageWith c)

omit [BraidedCategory C] in
/-- `toLensWith c` sends a product of morphisms to the product of their lenses. -/
lemma toLensWith_tensorHom (c : ∀ P : C, P ⟶ P) {A B A' B' : MultidirectionalCategory C}
    (g : A ⟶ B) (g' : A' ⟶ B') :
    (toLensWith c).map (g ⊗ₘ g') = (toLensWith c).map g ⊗ₘ (toLensWith c).map g' := by
  refine (FreeDirectedTapedCategory.lift_map_tensorHom baseLens (transferImageWith c) g g').trans
    ?_
  erw [Category.id_comp, Category.comp_id]
  rfl

omit [BraidedCategory C] in
/-- `toLensWith c` sends the transfer to the right of $Y \boxtimes Z^{\mathrm{op}}$ to the
identity lens beside the image of the transfer, followed by the right unitor. -/
lemma toLensWith_whiskeredTransfer (c : ∀ P : C, P ⟶ P) (α : UID) (Y Z M : C) :
    (toLensWith c).map (whiskeredTransfer α Y Z M) =
      Lens.tensorHom (𝟙 (⟨Y, Z⟩ : Lens C)) (Lens.mk' (toUnit M) (fst M (𝟙_ C) ≫ c M)) ≫
        Lens.base (ρ_ Y).hom (ρ_ Z).inv := by
  rw [whiskeredTransfer, Functor.map_comp, Functor.map_comp, Functor.map_comp, ← id_tensorHom,
    toLensWith_tensorHom, CategoryTheory.Functor.map_id]
  change Lens.base (𝟙 (Y ⊗ M)) (𝟙 (Z ⊗ M)) ≫
      Lens.tensorHom (𝟙 (⟨Y, Z⟩ : Lens C))
        (Lens.mk' (toUnit M) (fst M (𝟙_ C) ≫ c M ≫ eqToHom rfl)) ≫
      Lens.base (𝟙 (Y ⊗ 𝟙_ C)) (𝟙 (Z ⊗ 𝟙_ C)) ≫ Lens.base (ρ_ Y).hom (ρ_ Z).inv = _
  rw [eqToHom_refl, Category.comp_id, Lens.base_comp, Category.id_comp, Category.comp_id]
  exact (Lens.base_id (C := C) ⟨Y ⊗ M, Z ⊗ M⟩).symm ▸ Category.id_comp _

omit [BraidedCategory C] in
/-- The lens of a normal form under `toLensWith c`: the reverse chain reads the incoming value
and the saved value after `c M`. -/
theorem toLensWith_normalExpression (c : ∀ P : C, P ⟶ P) (α : UID) {X W Y Z : C} (M : C)
    (l : X ⟶ Y ⊗ M) (r : Z ⊗ M ⟶ W) :
    (toLensWith c).map (normalExpression α M l r) =
      Lens.mk' (l ≫ fst Y M) (lift (snd X Z) (fst X Z ≫ l ≫ snd Y M ≫ c M) ≫ r) := by
  have hcomp : (toLensWith c).map (normalExpression α M l r) =
      Lens.base l r ≫
        Lens.tensorHom (𝟙 (⟨Y, Z⟩ : Lens C)) (Lens.mk' (toUnit M) (fst M (𝟙_ C) ≫ c M)) ≫
        Lens.base (ρ_ Y).hom (ρ_ Z).inv := by
    rw [normalExpression, Functor.map_comp, toLensWith_whiskeredTransfer]
    rfl
  rw [hcomp]
  ext
  · simp [Lens.mk', Lens.tensorHom, rightUnitor_hom]
  · simp only [Lens.comp_revMap, Lens.base_revMap, Lens.base_fwdMap, Lens.mk', lift_snd_assoc]
    congr 1
    ext <;> simp [Lens.tensorHom]

omit [BraidedCategory C] in
/-- If the paper's (A3) held in the free construction for `h`, every family of
endomorphisms `c` would commute with `h`, since `toLensWith c` sends the two sides of (A3)
to lenses whose reverse maps are $h ; c_{M'}$ and $c_M ; h$. -/
theorem naturality_of_transfer_sliding (c : ∀ P : C, P ⟶ P) (α : UID) {M M' : C}
    (h : M ⟶ M') (hs : base h (𝟙 M') ≫ transfer α M' = base (𝟙 M) h ≫ transfer α M) :
    h ≫ c M' = c M ≫ h := by
  have hrev := congrArg (fun F => ((toLensWith c).map F).revMap) hs
  change (Lens.base h (𝟙 M') ≫ Lens.mk' (toUnit M') (fst M' (𝟙_ C) ≫ c M' ≫ eqToHom rfl)).revMap =
    (Lens.base (𝟙 M) h ≫ Lens.mk' (toUnit M) (fst M (𝟙_ C) ≫ c M ≫ eqToHom rfl)).revMap at hrev
  simp only [Lens.comp_revMap, Lens.base_revMap, Lens.base_fwdMap, Lens.mk', eqToHom_refl,
    Category.comp_id, lift_snd_assoc, lift_fst_assoc] at hrev
  have := lift (𝟙 M) (toUnit M) ≫= hrev
  simpa using this

end MultidirectionalCategory

section Types

open MultidirectionalCategory

/-- The endomorphism of a type that sends every element to one element chosen by
`Classical.choice`. It is constant, and it is not natural. -/
noncomputable def chosenEndo (P : Type u) : P ⟶ P :=
  TypeCat.ofHom fun p => Classical.choice ⟨p⟩

/-- `chosenEndo` does not commute with negation on `Bool`. -/
theorem chosenEndo_not_natural :
    (TypeCat.ofHom not : Bool ⟶ Bool) ≫ chosenEndo Bool ≠
      chosenEndo Bool ≫ (TypeCat.ofHom not : Bool ⟶ Bool) := by
  intro h
  have := congrArg (fun f : Bool ⟶ Bool => f true) h
  change Classical.choice (⟨!true⟩ : Nonempty Bool) = !Classical.choice (⟨true⟩ : Nonempty Bool)
    at this
  generalize Classical.choice (⟨true⟩ : Nonempty Bool) = b at this
  cases b <;> simp at this

/-- (A3), "Transfers slide", of the paper does not hold in the free
construction `MultidirectionalCategory C`, where (A2) and (A3) are not imposed. The witness
is over the category of types, with `Bool` as the residual and negation as `h`:
$(\neg \boxtimes \mathrm{id}^{\mathrm{op}}) ; \tau(\mathrm{Bool}) \neq (\mathrm{id} \boxtimes
\neg^{\mathrm{op}}) ; \tau(\mathrm{Bool})$. -/
theorem transfer_sliding_not_derivable (α : UID) :
    base (C := Type) (TypeCat.ofHom not) (𝟙 Bool) ≫ transfer α Bool ≠
      base (𝟙 Bool) (TypeCat.ofHom not) ≫ transfer α Bool := fun hs =>
  chosenEndo_not_natural (naturality_of_transfer_sliding chosenEndo α _ hs)

/-- Glue does not preserve composition in the free construction `MultidirectionalCategory C`,
where (A2) and (A3) of the paper are not imposed. The witness is over the
category of types, with `Bool` on both chains. For the base morphisms $\mathrm{id} \boxtimes
\neg^{\mathrm{op}}$ and $\mathrm{id} \boxtimes \mathrm{true}^{\mathrm{op}}$ of
$\mathrm{Bool} \boxtimes \mathrm{Bool}^{\mathrm{op}}$, the glue of the composite runs the
constant `true` before negation, and the composite of the glues runs them in the other
order. $\Phi$ preserves the same composite, since it is a functor. -/
theorem glue_comp_ne_comp_glue :
    glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not) ≫
        base (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) ≠
      glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not)) ≫
        glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) := by
  rw [glue_base_comp, glue_base, glue_base, glue_base]
  intro h
  have := congrArg (fun f : Bool ⊗ Bool ⟶ Bool ⊗ Bool => f (true, true)) h
  simp only at this
  change ((true, false) : Bool × Bool) = (true, true) at this
  simp at this

end Types

end LeanNCD
