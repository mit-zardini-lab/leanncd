/-
Written by Claude Opus 5.5, effort default, 2026-11-29.
-/
import para.registries.ReverseDerivative

/-!
# Endogenous linearity and the holding chain

The authors proposed on 2026-11-29 that the wires of a backward chain be divided into
exogenous wires, which carry values the chain grabs and only reads, and endogenous wires,
which carry cotangents. A morphism `f : E ⊗ A ⟶ B` of the backward chain, with `E`
exogenous and `A`, `B` endogenous, is endogenously linear when it is linear in `A` for
every value of `E`. The nonlinear part of each backward equation runs on a holding chain
before the backward chain, and the backward pass is the glue of the two chains. The
reasoning is in the project notes Chain and Endogenous Linearity.md`.

This file states the construction in a cartesian category with a left-additive structure,
the setting of `para/registries/ReverseDerivative.lean`.

* `ContextFibre E` is the simple slice over `E`. A morphism `A ⟶ B` is a morphism
  `E ⊗ A ⟶ B` of `C`, and two morphisms compose by copying `E` (`fibreComp`).
  `ContextFibre.reindex x` reads `E` through `x : E' ⟶ E`.
* `EndogenouslyLinear f` states linearity in the endogenous input on generalized elements,
  so that no point of `E` is needed. It is closed under the identity, composition,
  reindexing and addition, and composition preserves addition on both sides. `LinearFibre E`
  is the resulting category $L[E]$.
* `sum_natural_iff` and `zero_natural_iff` state that the sum and the zero, which are the
  copy and the deletion of the reverse chain read in `C`, are natural for `f` exactly when
  `f` is additive and keeps zero.
* `endogenouslyLinear_R` states that the reverse derivative `R f : X ⊗ Y ⟶ X` is
  endogenously linear, with `X` exogenous.
* `Residual f` is a residual object `M`, a holding morphism `X ⟶ M` and an endogenously
  linear backward morphism `M ⊗ Y ⟶ X` whose reindexing along the holding morphism is
  `R f`. `Residual.standard` saves the input. `Residual.comp` composes residuals: the
  residual objects nest, and the backward morphisms run in the reverse order, by the chain
  rule.

the diagram library's counterpart of the residual is `para/registries/derivative.py:Residual`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The composite in the context fibre over `E`: `f` runs on a copy of `E`, and `g` reads
the other copy with the result of `f`. -/
def fibreComp {E A B D : C} (f : E ⊗ A ⟶ B) (g : E ⊗ B ⟶ D) : E ⊗ A ⟶ D :=
  lift (fst E A) f ≫ g

/-- The reindexing of `f : E ⊗ A ⟶ B` along `x : E' ⟶ E`, which reads `E` through `x`. -/
def fibreReindex {E' E A B : C} (x : E' ⟶ E) (f : E ⊗ A ⟶ B) : E' ⊗ A ⟶ B :=
  lift (fst E' A ≫ x) (snd E' A) ≫ f

theorem lift_comp_lift_fst {T E A B : C} (e : T ⟶ E) (a : T ⟶ A) (f : E ⊗ A ⟶ B) :
    lift e a ≫ lift (fst E A) f = lift e (lift e a ≫ f) := by
  rw [comp_lift, lift_fst]

theorem lift_comp_lift_fst_assoc {T E A B D : C} (e : T ⟶ E) (a : T ⟶ A) (f : E ⊗ A ⟶ B)
    (g : E ⊗ B ⟶ D) : lift e a ≫ lift (fst E A) f ≫ g = lift e (lift e a ≫ f) ≫ g := by
  rw [← Category.assoc, lift_comp_lift_fst]

theorem lift_comp_reindex {T E' E A : C} (e : T ⟶ E') (a : T ⟶ A) (x : E' ⟶ E) :
    lift e a ≫ lift (fst E' A ≫ x) (snd E' A) = lift (e ≫ x) a := by
  rw [comp_lift, lift_fst_assoc, lift_snd]

theorem lift_comp_reindex_assoc {T E' E A B : C} (e : T ⟶ E') (a : T ⟶ A) (x : E' ⟶ E)
    (f : E ⊗ A ⟶ B) : lift e a ≫ lift (fst E' A ≫ x) (snd E' A) ≫ f = lift (e ≫ x) a ≫ f := by
  rw [← Category.assoc, lift_comp_reindex]

@[simp]
theorem fibreComp_snd {E A B : C} (f : E ⊗ A ⟶ B) : fibreComp (snd E A) f = f := by
  simp [fibreComp]

@[simp]
theorem fibreComp_to_snd {E A B : C} (f : E ⊗ A ⟶ B) : fibreComp f (snd E B) = f := by
  simp [fibreComp]

theorem fibreComp_assoc {E A B D F : C} (f : E ⊗ A ⟶ B) (g : E ⊗ B ⟶ D) (h : E ⊗ D ⟶ F) :
    fibreComp (fibreComp f g) h = fibreComp f (fibreComp g h) := by
  simp only [fibreComp, lift_comp_lift_fst_assoc]

/-- The context fibre $\mathcal{C}[E]$ over the exogenous object `E`, the simple slice of
Cockett et al., *Reverse Derivative Categories* (CSL 2020). Its objects are those of `C`. -/
@[ext]
structure ContextFibre (E : C) where
  /-- The object of `C`. -/
  of : C

namespace ContextFibre

variable {E : C}

/-- A morphism `A ⟶ B` of the context fibre over `E`, a morphism `E ⊗ A ⟶ B` of `C`. -/
@[ext]
structure Hom (A B : ContextFibre E) where
  /-- The morphism of `C`. -/
  hom : E ⊗ A.of ⟶ B.of

instance category : Category (ContextFibre E) where
  Hom := Hom
  id A := ⟨snd E A.of⟩
  comp f g := ⟨fibreComp f.hom g.hom⟩
  id_comp f := Hom.ext (fibreComp_snd f.hom)
  comp_id f := Hom.ext (fibreComp_to_snd f.hom)
  assoc f g h := Hom.ext (fibreComp_assoc f.hom g.hom h.hom)

@[simp]
theorem comp_hom {A B D : ContextFibre E} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).hom = fibreComp f.hom g.hom := rfl

@[simp]
theorem id_hom (A : ContextFibre E) : Hom.hom (𝟙 A) = snd E A.of := rfl

/-- The reindexing functor $\mathcal{C}[E] \to \mathcal{C}[E']$ along `x : E' ⟶ E`. -/
def reindex {E' : C} (x : E' ⟶ E) : ContextFibre E ⥤ ContextFibre E' where
  obj A := ⟨A.of⟩
  map f := ⟨fibreReindex x f.hom⟩
  map_id A := Hom.ext (by simp [fibreReindex])
  map_comp f g := Hom.ext (by
    simp only [comp_hom, fibreReindex, fibreComp, lift_comp_lift_fst_assoc,
      lift_comp_reindex_assoc])

end ContextFibre

section Linear

variable [LeftAdditive C]

/-- A morphism `f : E ⊗ A ⟶ B` is endogenously linear when it is additive and keeps zero in
its endogenous input `A`, for every generalized element `e : T ⟶ E` of its exogenous
input. -/
structure EndogenouslyLinear {E A B : C} (f : E ⊗ A ⟶ B) : Prop where
  /-- Additivity in the endogenous input. -/
  add {T : C} (e : T ⟶ E) (a a' : T ⟶ A) : lift e (a + a') ≫ f = lift e a ≫ f + lift e a' ≫ f
  /-- The zero of the endogenous input goes to zero. -/
  zero {T : C} (e : T ⟶ E) : lift e 0 ≫ f = 0

namespace EndogenouslyLinear

variable {E A B D : C}

/-- The identity of the context fibre, the projection to the endogenous input, is linear. -/
theorem id : EndogenouslyLinear (snd E A) where
  add e a a' := by simp
  zero e := by simp

/-- Endogenously linear morphisms compose in the context fibre. -/
theorem comp {f : E ⊗ A ⟶ B} {g : E ⊗ B ⟶ D} (hf : EndogenouslyLinear f)
    (hg : EndogenouslyLinear g) : EndogenouslyLinear (fibreComp f g) where
  add e a a' := by
    simp only [fibreComp, lift_comp_lift_fst_assoc]
    rw [hf.add, hg.add]
  zero e := by
    simp only [fibreComp, lift_comp_lift_fst_assoc]
    rw [hf.zero, hg.zero]

/-- Reindexing along any morphism of the exogenous input keeps linearity. -/
theorem reindex {E' : C} (x : E' ⟶ E) {f : E ⊗ A ⟶ B} (hf : EndogenouslyLinear f) :
    EndogenouslyLinear (fibreReindex x f) where
  add e a a' := by
    simp only [fibreReindex, lift_comp_reindex_assoc]
    exact hf.add _ _ _
  zero e := by
    simp only [fibreReindex, lift_comp_reindex_assoc]
    exact hf.zero _

/-- The sum of two endogenously linear morphisms is endogenously linear. -/
theorem add' {f g : E ⊗ A ⟶ B} (hf : EndogenouslyLinear f) (hg : EndogenouslyLinear g) :
    EndogenouslyLinear (f + g) where
  add e a a' := by
    simp only [LeftAdditive.comp_add, hf.add, hg.add]
    exact add_add_add_comm _ _ _ _
  zero e := by simp only [LeftAdditive.comp_add, hf.zero, hg.zero, add_zero]

/-- The zero morphism is endogenously linear. -/
theorem zero' : EndogenouslyLinear (0 : E ⊗ A ⟶ B) where
  add e a a' := by simp only [LeftAdditive.comp_zero, add_zero]
  zero e := LeftAdditive.comp_zero _

end EndogenouslyLinear

section LinearCategory

variable {E A B D : C}

/-- Composition in the context fibre preserves addition in its second argument. -/
theorem fibreComp_add (f : E ⊗ A ⟶ B) (g g' : E ⊗ B ⟶ D) :
    fibreComp f (g + g') = fibreComp f g + fibreComp f g' :=
  LeftAdditive.comp_add _ _ _

/-- Composition in the context fibre sends zero in its second argument to zero. -/
theorem fibreComp_zero (f : E ⊗ A ⟶ B) : fibreComp f (0 : E ⊗ B ⟶ D) = 0 :=
  LeftAdditive.comp_zero _

/-- Composition in the context fibre preserves addition in its first argument when the
second is endogenously linear. -/
theorem add_fibreComp (f f' : E ⊗ A ⟶ B) {g : E ⊗ B ⟶ D} (hg : EndogenouslyLinear g) :
    fibreComp (f + f') g = fibreComp f g + fibreComp f' g :=
  hg.add _ _ _

/-- Composition in the context fibre sends zero in its first argument to zero when the
second is endogenously linear. -/
theorem zero_fibreComp {g : E ⊗ B ⟶ D} (hg : EndogenouslyLinear g) :
    fibreComp (0 : E ⊗ A ⟶ B) g = 0 :=
  hg.zero _

end LinearCategory

/-- The linear fibre $L[E]$ over the exogenous object `E`: the objects of `C`, with the
endogenously linear morphisms of the context fibre. Its hom-sets are commutative monoids,
by `EndogenouslyLinear.add'` and `EndogenouslyLinear.zero'`, and its composition preserves
the addition on both sides, by `fibreComp_add` and `add_fibreComp`. -/
@[ext]
structure LinearFibre (E : C) where
  /-- The object of `C`. -/
  of : C

namespace LinearFibre

variable {E : C}

/-- A morphism `A ⟶ B` of the linear fibre, an endogenously linear `E ⊗ A ⟶ B`. -/
@[ext]
structure Hom (A B : LinearFibre E) where
  /-- The morphism of `C`. -/
  hom : E ⊗ A.of ⟶ B.of
  /-- The morphism is endogenously linear. -/
  linear : EndogenouslyLinear hom

instance category : Category (LinearFibre E) where
  Hom := Hom
  id A := ⟨snd E A.of, EndogenouslyLinear.id⟩
  comp f g := ⟨fibreComp f.hom g.hom, f.linear.comp g.linear⟩
  id_comp f := Hom.ext (fibreComp_snd f.hom)
  comp_id f := Hom.ext (fibreComp_to_snd f.hom)
  assoc f g h := Hom.ext (fibreComp_assoc f.hom g.hom h.hom)

end LinearFibre

section Naturality

variable {E A B : C}

/-- The product in the context fibre of two morphisms, each reading its own factor of the
endogenous input and a copy of the exogenous input. -/
def fibrePar {A' B' : C} (f : E ⊗ A ⟶ B) (g : E ⊗ A' ⟶ B') : E ⊗ (A ⊗ A') ⟶ B ⊗ B' :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ f) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ g)

/-- The sum of the two factors of the endogenous input, which is the copy of the reverse
chain read in `C`. -/
def fibreSum (E A : C) : E ⊗ (A ⊗ A) ⟶ A := snd E (A ⊗ A) ≫ (fst A A + snd A A)

/-- The zero of the endogenous input, which is the deletion of the reverse chain read in
`C`. -/
def fibreZero (E A : C) : E ⊗ 𝟙_ C ⟶ A := 0

/-- The sum is natural for `f` exactly when `f` is additive in its endogenous input. On a
reverse chain the sum is the copy, so the copy of the reverse chain is natural on the
endogenously additive morphisms. -/
theorem sum_natural_iff (f : E ⊗ A ⟶ B) :
    fibreComp (fibrePar f f) (fibreSum E B) = fibreComp (fibreSum E A) f ↔
      ∀ {T : C} (e : T ⟶ E) (a a' : T ⟶ A),
        lift e (a + a') ≫ f = lift e a ≫ f + lift e a' ≫ f := by
  have lhs : fibreComp (fibrePar f f) (fibreSum E B) =
      lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ f + lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ f := by
    simp [fibreComp, fibrePar, fibreSum, LeftAdditive.comp_add]
  have rhs : fibreComp (fibreSum E A) f =
      lift (fst _ _) (snd _ _ ≫ fst _ _ + snd _ _ ≫ snd _ _) ≫ f := by
    simp [fibreComp, fibreSum, LeftAdditive.comp_add]
  rw [lhs, rhs]
  constructor
  · intro h T e a a'
    have key : lift e (a + a') =
        lift e (lift a a') ≫ lift (fst E (A ⊗ A)) (snd _ _ ≫ fst _ _ + snd _ _ ≫ snd _ _) := by
      simp [LeftAdditive.comp_add]
    rw [key, Category.assoc, ← h, LeftAdditive.comp_add]
    simp only [lift_comp_lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd]
  · intro h
    exact (h _ _ _).symm

/-- The zero is natural for `f` exactly when `f` sends the zero of its endogenous input to
zero. On a reverse chain the zero is the deletion. -/
theorem zero_natural_iff (f : E ⊗ A ⟶ B) :
    fibreComp (fibreZero E A) f = fibreZero E B ↔ ∀ {T : C} (e : T ⟶ E), lift e 0 ≫ f = 0 := by
  constructor
  · intro h T e
    have key : lift e (0 : T ⟶ A) = lift e (toUnit T) ≫ lift (fst E (𝟙_ C)) 0 := by
      rw [lift_comp_lift_fst, LeftAdditive.comp_zero]
    rw [key, Category.assoc]
    have h' : lift (fst E (𝟙_ C)) (0 : E ⊗ 𝟙_ C ⟶ A) ≫ f = 0 := h
    rw [h', LeftAdditive.comp_zero]
  · intro h
    exact h _

/-- An endogenously linear morphism makes the sum natural. -/
theorem EndogenouslyLinear.sum_natural {f : E ⊗ A ⟶ B} (hf : EndogenouslyLinear f) :
    fibreComp (fibrePar f f) (fibreSum E B) = fibreComp (fibreSum E A) f :=
  (sum_natural_iff f).2 hf.add

/-- An endogenously linear morphism makes the zero natural. -/
theorem EndogenouslyLinear.zero_natural {f : E ⊗ A ⟶ B} (hf : EndogenouslyLinear f) :
    fibreComp (fibreZero E A) f = fibreZero E B :=
  (zero_natural_iff f).2 hf.zero

/-- A morphism is endogenously linear exactly when the sum and the zero, the copy and the
deletion of the reverse chain, are natural for it. -/
theorem endogenouslyLinear_iff_natural (f : E ⊗ A ⟶ B) :
    EndogenouslyLinear f ↔
      fibreComp (fibrePar f f) (fibreSum E B) = fibreComp (fibreSum E A) f ∧
        fibreComp (fibreZero E A) f = fibreZero E B := by
  rw [sum_natural_iff, zero_natural_iff]
  exact ⟨fun h => ⟨h.add, h.zero⟩, fun h => ⟨h.1, h.2⟩⟩

end Naturality

end Linear

section Residual

variable [ReverseDerivativeCategory C]

open ReverseDerivative

/-- The reverse derivative `R f : X ⊗ Y ⟶ X` is endogenously linear, with the input `X`
exogenous and the cotangent `Y` endogenous, by RD.2. It is a morphism `Y ⟶ X` of the
linear fibre over `X`. -/
theorem endogenouslyLinear_R {X Y : C} (f : X ⟶ Y) : EndogenouslyLinear (R f) where
  add e a a' := ReverseDerivativeCategory.R_additive_snd f e a a'
  zero e := ReverseDerivativeCategory.R_zero_snd f e

/-- The residual of a component `f : X ⟶ Y`. The holding chain runs `hold : X ⟶ M`, the
nonlinear part of the backward equation. The backward chain runs `back : M ⊗ Y ⟶ X`, which
is endogenously linear. Reading the residual object through the holding morphism gives the
reverse derivative. *Models are Morphisms*, the paper, calls `M` the
residual, and the diagram library's counterpart is `para/registries/derivative.py:Residual`. -/
structure Residual {X Y : C} (f : X ⟶ Y) where
  /-- The residual object, which the holding chain drops for the backward chain. -/
  M : C
  /-- The holding morphism, run on the holding chain. -/
  hold : X ⟶ M
  /-- The backward morphism, run on the backward chain. -/
  back : M ⊗ Y ⟶ X
  /-- The backward morphism is endogenously linear. -/
  linear : EndogenouslyLinear back
  /-- The glue of the holding and backward morphisms is the reverse derivative. -/
  glue : fibreReindex hold back = R f

namespace Residual

/-- The standard residual saves the input: `M = X`, and the backward morphism is `R f`. -/
def standard {X Y : C} (f : X ⟶ Y) : Residual f where
  M := X
  hold := 𝟙 X
  back := R f
  linear := endogenouslyLinear_R f
  glue := by simp [fibreReindex]

/-- The residual of a composite. The residual object is `M_f ⊗ M_g`, and the holding chain
runs `hold_f` beside `f ; hold_g`. The backward chain runs `back_g` and then `back_f`, each
reading its own factor of the residual object. The glue is `R (f ≫ g)` by the chain rule. -/
def comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (rf : Residual f) (rg : Residual g) :
    Residual (f ≫ g) where
  M := rf.M ⊗ rg.M
  hold := lift rf.hold (f ≫ rg.hold)
  back := fibreComp (fibreReindex (snd rf.M rg.M) rg.back) (fibreReindex (fst rf.M rg.M) rf.back)
  linear := (rg.linear.reindex _).comp (rf.linear.reindex _)
  glue := by
    rw [ReverseDerivative.R_comp, ← rf.glue, ← rg.glue]
    simp only [fibreReindex, fibreComp, lift_comp_reindex_assoc, Category.assoc]
    simp [comp_lift_assoc]

@[simp]
theorem comp_M {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (rf : Residual f) (rg : Residual g) :
    (rf.comp rg).M = rf.M ⊗ rg.M := rfl

end Residual

end Residual

end LeanNCD
