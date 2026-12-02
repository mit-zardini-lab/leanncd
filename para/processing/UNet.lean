/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.Optic

/-!
# The U-Net as a composite of optics

*Models are Morphisms*, the paper, says that a U-Net reuses
data in a last-in, first-out order, and the last paragraph of the appendix "Optics, Lenses
and Reverse Derivatives" of the paper says that composing optics nests
their residuals in that order. This file states a U-Net in that form.

A level of a U-Net is an optic representative `⟨down | up⟩_S`. Its forward map
`down : X ⟶ X' ⊗ S` is the down path, which passes a smaller feature map `X'` to the next
level and saves the skip connection `S` as the residual. Its reverse map `up : S ⊗ Z' ⟶ Z`
is the up path, which reads the skip connection beside the output `Z'` of the deeper levels.
The reverse map is an ordinary morphism of `C`, read in the reverse direction. It need not
be a derivative.

`UNet.Levels` is a list of levels, `UNet.Levels.toRep` composes them, and
`UNet.Levels.toRep_residual` proves that the residual of the composite is the product of
the skip connections, the first level's outermost. `UNet.Levels.toRep_revMap_cons` shows
that the reverse map of the inner levels runs before the outer up path, so the skip
connection saved first is read last.

A U-Net is stated in two forms, and `UNet.closeHom_comp_bottom` proves that they agree.

- The levels form an optic `X ⊠ Z^op ⟶ X' ⊠ Z'^op` with a hole at the bottom. `UNet.close`
  fills the hole with the bottleneck `b : X' ⟶ Z'`, and `UNet.close_comp` proves that
  closing a composite is closing the outer level around the closed inner one. `UNet.run`
  closes the levels, and `UNet.run_cons` states that a U-Net of depth `n + 1` wraps the
  U-Net of depth `n`.
- The bottleneck is part of the optic. `UNet.bottom b : X' ⊠ Z'^op ⟶ 𝟙 ⊠ 𝟙` runs `b` and
  saves its output as the residual, and its reverse map loads it. `UNet.bottom_toHom` proves
  that it is the base optic of `b` followed by the transfer of `Z'`, so the bottom of the U
  is a transfer. `UNet.Levels.closedRep` is the U-Net as one optic `X ⊠ Z^op ⟶ 𝟙 ⊠ 𝟙`, and
  `UNet.ev_eq_closeHom` reads the evaluation of such an optic, which is the glue of the
  paper, as its closure with the identity of the unit.

the diagram library has no U-Net module. Its `para/validate_loop_seeds.py` writes the expansion path of a
U-Net as a repeated block whose grab reads the slot dropped at the iteration `N - 1 - i`,
which is the same last-in, first-out order. The vault note the project notes
states what the construction leaves out.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace UNet

/-- One level of a U-Net, `⟨down | up⟩_skip : X ⊠ Z^op ⟶ X' ⊠ Z'^op`. -/
def level {X Z X' Z' : C} (skip : C) (down : X ⟶ X' ⊗ skip) (up : skip ⊗ Z' ⟶ Z) :
    Optic.Rep (C := C) ⟨X, Z⟩ ⟨X', Z'⟩ :=
  ⟨skip, down, up⟩

/-- A list of levels of a U-Net, from the outermost to the innermost. -/
inductive Levels : Optic C → Optic C → Type (max u v)
  | nil (A : Optic C) : Levels A A
  | cons {A B D : Optic C} (outer : Optic.Rep A B) (inner : Levels B D) : Levels A D

namespace Levels

/-- The composite of the levels, as a representative of an optic. -/
def toRep : {A B : Optic C} → Levels A B → Optic.Rep A B
  | _, _, nil A => Optic.Rep.id A
  | _, _, cons outer inner => outer.comp inner.toRep

/-- The product of the skip connections, `S₀ ⊗ (S₁ ⊗ (… ⊗ 𝟙))`, the outermost first. -/
def residual : {A B : Optic C} → Levels A B → C
  | _, _, nil _ => 𝟙_ C
  | _, _, cons outer inner => outer.residual ⊗ inner.residual

/-- The residual of the composite of the levels is the product of their skip connections,
nested with the first level outermost. The first skip connection saved is the last one
read. -/
lemma toRep_residual {A B : Optic C} (p : Levels A B) : p.toRep.residual = p.residual := by
  induction p with
  | nil A => rfl
  | cons outer inner ih => exact congrArg (outer.residual ⊗ ·) ih

end Levels

/-- Close an optic `X ⊠ Z^op ⟶ X' ⊠ Z'^op` with a bottleneck `b : X' ⟶ Z'`, giving the
morphism `X ⟶ Z` of `C` that runs the forward map, the bottleneck and the reverse map. -/
def close {A B : Optic C} (F : Optic.Rep A B) (b : B.fwd ⟶ B.rev) : A.fwd ⟶ A.rev :=
  F.fwdMap ≫ b ▷ F.residual ≫ (β_ B.rev F.residual).hom ≫ F.revMap

/-- Closing is invariant under sliding a morphism between the forward and the reverse map, so
two representatives of one optic close to the same morphism. -/
lemma close_slide {A B : Optic C} {F₁ F₂ : Optic.Rep A B} (hF : Optic.Slide F₁ F₂)
    (b : B.fwd ⟶ B.rev) : close F₁ b = close F₂ b := by
  obtain ⟨h, l, r'⟩ := hF
  simp only [close, Category.assoc]
  rw [whisker_exchange_assoc, braiding_naturality_right_assoc]

/-- Closing an optic with a bottleneck, well defined on classes. -/
def closeHom {A B : Optic C} (f : A ⟶ B) (b : B.fwd ⟶ B.rev) : A.fwd ⟶ A.rev :=
  Quot.lift (fun F : Optic.Rep A B => close F b) (fun _ _ h => close_slide h b) f

/-- Closing the identity with a bottleneck gives the bottleneck. -/
lemma close_id (A : Optic C) (b : A.fwd ⟶ A.rev) : close (Optic.Rep.id A) b = b := by
  simp only [close, Optic.Rep.id]
  rw [← rightUnitor_inv_naturality_assoc, rightUnitor_inv_braiding_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Closing a composite of optics is closing the outer optic around the closed inner one.
The residual `N` that the inner optic saves last is read first, which is the last-in,
first-out order of the skip connections of a U-Net. -/
lemma close_comp {A B D : Optic C} (F : Optic.Rep A B) (G : Optic.Rep B D)
    (b : D.fwd ⟶ D.rev) : close (F.comp G) b = close F (close G b) := by
  simp only [close, Optic.Rep.comp, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc,
    braiding_naturality_left_assoc G.revMap F.residual,
    reassoc_of% (Optic.braiding_comp_assoc_core D.rev G.residual F.residual)]

/-- A U-Net, as its levels and its bottleneck, run as a morphism of `C`. -/
def run {A B : Optic C} (levels : Levels A B) (bottleneck : B.fwd ⟶ B.rev) :
    A.fwd ⟶ A.rev :=
  close levels.toRep bottleneck

/-- A U-Net of no levels runs the bottleneck. -/
lemma run_nil (A : Optic C) (bottleneck : A.fwd ⟶ A.rev) :
    run (Levels.nil A) bottleneck = bottleneck :=
  close_id A bottleneck

/-- A U-Net with an outer level runs the outer down path, the inner U-Net, and the outer up
path. -/
lemma run_cons {A B D : Optic C} (outer : Optic.Rep A B) (inner : Levels B D)
    (bottleneck : D.fwd ⟶ D.rev) :
    run (Levels.cons outer inner) bottleneck = close outer (run inner bottleneck) :=
  close_comp outer inner.toRep bottleneck

/-- A U-Net of one level runs `down₀`, the bottleneck `b` beside the skip connection `S₀`,
and `up₀`, in that order. -/
lemma run_one_level {X₀ Z₀ X₁ Z₁ S₀ : C} (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀)
    (b : X₁ ⟶ Z₁) :
    run (Levels.cons (level S₀ down₀ up₀) (Levels.nil ⟨X₁, Z₁⟩)) b =
      down₀ ≫ b ▷ S₀ ≫ (β_ Z₁ S₀).hom ≫ up₀ := by
  rw [run_cons, run_nil]
  rfl

/-- A U-Net of two levels runs `down₀`, `down₁`, the bottleneck `b`, `up₁` and `up₀`, in
that order. The skip connection `S₁` saved by `down₁` is read by `up₁` before `S₀` is read
by `up₀`. -/
lemma run_two_levels {X₀ Z₀ X₁ Z₁ X₂ Z₂ S₀ S₁ : C}
    (down₀ : X₀ ⟶ X₁ ⊗ S₀) (up₀ : S₀ ⊗ Z₁ ⟶ Z₀)
    (down₁ : X₁ ⟶ X₂ ⊗ S₁) (up₁ : S₁ ⊗ Z₂ ⟶ Z₁) (b : X₂ ⟶ Z₂) :
    run (Levels.cons (level S₀ down₀ up₀) (Levels.cons (level S₁ down₁ up₁)
        (Levels.nil ⟨X₂, Z₂⟩))) b =
      down₀ ≫ (down₁ ≫ b ▷ S₁ ≫ (β_ Z₂ S₁).hom ≫ up₁) ▷ S₀ ≫ (β_ Z₁ S₀).hom ≫ up₀ := by
  rw [run_cons, run_cons, run_nil]
  rfl

namespace Levels

/-- The forward map of the composite of the levels runs the outer down path first and saves
its skip connection outermost. -/
lemma toRep_fwdMap_cons {A B D : Optic C} (outer : Optic.Rep A B) (inner : Levels B D) :
    (cons outer inner).toRep.fwdMap =
      outer.fwdMap ≫ inner.toRep.fwdMap ▷ outer.residual ≫ (α_ _ _ _).hom ≫
        D.fwd ◁ (β_ inner.toRep.residual outer.residual).hom :=
  rfl

/-- The reverse map of the composite of the levels runs the reverse map of the inner levels,
which reads the inner skip connections, before the outer up path reads the outer skip
connection. The skip connection saved first is read last. -/
lemma toRep_revMap_cons {A B D : Optic C} (outer : Optic.Rep A B) (inner : Levels B D) :
    (cons outer inner).toRep.revMap =
      (α_ _ _ _).hom ≫ outer.residual ◁ inner.toRep.revMap ≫ outer.revMap :=
  rfl

/-- The number of levels. -/
def depth : {A B : Optic C} → Levels A B → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ inner => inner.depth + 1

end Levels

/-- Closing the class of a representative is closing the representative. -/
lemma closeHom_toHom {A B : Optic C} (F : Optic.Rep A B) (b : B.fwd ⟶ B.rev) :
    closeHom F.toHom b = close F b :=
  rfl

/-- Closing the identity optic with a bottleneck gives the bottleneck. -/
lemma closeHom_id (A : Optic C) (b : A.fwd ⟶ A.rev) : closeHom (𝟙 A) b = b :=
  close_id A b

/-- Closing a composite of optics is closing the outer optic around the closed inner one,
on classes. -/
lemma closeHom_comp {A B D : Optic C} (f : A ⟶ B) (g : B ⟶ D) (b : D.fwd ⟶ D.rev) :
    closeHom (f ≫ g) b = closeHom f (closeHom g b) := by
  obtain ⟨F, rfl⟩ := Optic.Rep.toHom_surjective f
  obtain ⟨G, rfl⟩ := Optic.Rep.toHom_surjective g
  exact close_comp F G b

/-- Closing the base optic `Optic.base f g` with `c` runs `f`, `c` and `g`. -/
lemma closeHom_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) (c : Y ⟶ Z) :
    closeHom (Optic.base f g) c = f ≫ c ≫ g := by
  change close (A := ⟨X, W⟩) (B := ⟨Y, Z⟩) ⟨𝟙_ C, f ≫ (ρ_ Y).inv, (λ_ Z).hom ≫ g⟩ c = _
  simp only [close, Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc, rightUnitor_inv_braiding_assoc,
    Iso.inv_hom_id_assoc]

/-- Closing the transfer optic `Optic.transfer P` with the identity of the unit gives the
identity of `P`. The value saved by the forward map is the value loaded by the reverse map. -/
lemma closeHom_transfer (P : C) : closeHom (Optic.transfer P) (𝟙 (𝟙_ C)) = 𝟙 P := by
  change close (A := ⟨P, P⟩) (B := ⟨𝟙_ C, 𝟙_ C⟩) ⟨P, (λ_ P).inv, (ρ_ P).hom⟩ (𝟙 _) = _
  simp only [close, id_whiskerRight, Category.id_comp, braiding_rightUnitor, Iso.inv_hom_id]

/-- The evaluation of an optic `X ⊠ Z^op ⟶ 𝟙 ⊠ 𝟙`, which is the glue of
*Models are Morphisms*, is its closure with the identity of the unit, up to unitors. -/
lemma ev_eq_closeHom {A : Optic C} (f : A ⟶ ⟨𝟙_ C, 𝟙_ C⟩) :
    Optic.ev f = (ρ_ A.fwd).hom ≫ closeHom f (𝟙 (𝟙_ C)) ≫ (λ_ A.rev).inv := by
  obtain ⟨⟨M, l, r⟩, rfl⟩ := Optic.Rep.toHom_surjective f
  have hβ : (β_ (𝟙_ C) M).hom = (λ_ M).hom ≫ (ρ_ M).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change l ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ r =
    (ρ_ A.fwd).hom ≫ (l ≫ 𝟙 (𝟙_ C) ▷ M ≫ (β_ (𝟙_ C) M).hom ≫ r) ≫ (λ_ A.rev).inv
  rw [hβ]
  monoidal

/-- The bottom of the U, the optic `X' ⊠ Z'^op ⟶ 𝟙 ⊠ 𝟙` of a bottleneck `b : X' ⟶ Z'`. Its
forward map runs `b` and saves the output as the residual, and its reverse map loads it.
The bottom turns the forward direction of the down path into the reverse direction of the
up path. -/
def bottom {X' Z' : C} (b : X' ⟶ Z') : Optic.Rep (C := C) ⟨X', Z'⟩ ⟨𝟙_ C, 𝟙_ C⟩ :=
  ⟨Z', b ≫ (λ_ Z').inv, (ρ_ Z').hom⟩

/-- The bottom of the U is the base optic of the bottleneck followed by the transfer of its
output, `Optic.base b 𝟙 ≫ Optic.transfer Z'`. -/
lemma bottom_toHom {X' Z' : C} (b : X' ⟶ Z') :
    (bottom b).toHom = Optic.base b (𝟙 Z') ≫ Optic.transfer Z' := by
  rw [Optic.base, Optic.transfer, Optic.mk'_comp]
  refine Optic.Rep.toHom_eq_of_slide (λ_ Z').hom _ _ _ _ ?_ ?_
  · simp only [Category.assoc]
    rw [← whiskerLeft_comp, braiding_leftUnitor]
    monoidal
  · monoidal

/-- Closing the bottom of the U with the identity of the unit gives the bottleneck. -/
lemma close_bottom {X' Z' : C} (b : X' ⟶ Z') : close (bottom b) (𝟙 (𝟙_ C)) = b := by
  simp only [close, bottom, id_whiskerRight, Category.id_comp, Category.assoc,
    braiding_rightUnitor, Iso.inv_hom_id, Category.comp_id]

/-- Closing an optic with a bottleneck `b` is composing it with the bottom of the U and
closing the composite with the identity of the unit. The two forms of a U-Net agree: the
optic with a hole filled by `b`, and the optic to `𝟙 ⊠ 𝟙` that contains `b`. -/
lemma closeHom_comp_bottom {A B : Optic C} (f : A ⟶ B) (b : B.fwd ⟶ B.rev) :
    closeHom (f ≫ (bottom b).toHom) (𝟙 (𝟙_ C)) = closeHom f b := by
  rw [closeHom_comp, closeHom_toHom, close_bottom]

/-- The U-Net as one optic `X ⊠ Z^op ⟶ 𝟙 ⊠ 𝟙`: the composite of the levels followed by the
bottom of the U. -/
def Levels.closedRep {A B : Optic C} (p : Levels A B) (b : B.fwd ⟶ B.rev) :
    Optic.Rep A ⟨𝟙_ C, 𝟙_ C⟩ :=
  p.toRep.comp (bottom b)

/-- The residual of the closed U-Net is the product of the skip connections followed by the
output of the bottleneck, `(S₀ ⊗ (S₁ ⊗ (… ⊗ 𝟙))) ⊗ Z'`. The output of the bottleneck is
saved last and loaded first. -/
lemma Levels.closedRep_residual {A B : Optic C} (p : Levels A B) (b : B.fwd ⟶ B.rev) :
    (p.closedRep b).residual = p.residual ⊗ B.rev :=
  congrArg (· ⊗ B.rev) p.toRep_residual

/-- Closing the closed U-Net with the identity of the unit runs the U-Net. -/
lemma Levels.close_closedRep {A B : Optic C} (p : Levels A B) (b : B.fwd ⟶ B.rev) :
    close (p.closedRep b) (𝟙 (𝟙_ C)) = run p b := by
  rw [Levels.closedRep, close_comp, close_bottom]
  rfl

end UNet

end LeanNCD
