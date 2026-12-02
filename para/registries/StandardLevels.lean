/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.MarkovCategory.Basic
import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
import Mathlib.CategoryTheory.Widesubcategory
import para.algebra.Glue

/-!
# The standard levels of a deep learning model

*Models are Morphisms* (the paper, section "Seeded
Randomness") describes a deep learning model as a heterogeneous taped category over three
chains: the parameters in $\mathbf{BS}^{\mathrm{det}}$, the random seeds in $\mathbf{BS}$, and
the main chain in $\mathbf{BS}^{\mathrm{det}}$. Here $\mathbf{BS}$ is BorelStoch and
$\mathbf{BS}^{\mathrm{det}}$ is its deterministic subcategory. The parameters and the main
chain reach $\mathbf{BS}$ through the inclusion, and the seeds through the identity.

This module states the levels over any Markov category `M`. The deterministic part is a
parameter `Det` together with a strong monoidal functor `ι : Det ⥤ M`, because Mathlib does
not yet give the deterministic morphisms of a Markov category a monoidal structure.
the diagram library's counterpart is the order of the chains in `para/registries/object_lift.py` and in
the figures of `code/Heterogeneous.ipynb`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

/-- The three chains of a deep learning model, in the standard order of the paper. -/
inductive Level
  /-- The chain that holds the static parameters, in $\mathbf{BS}^{\mathrm{det}}$. -/
  | parameters
  /-- The chain that generates the random seeds, in $\mathbf{BS}$. -/
  | seeds
  /-- The main chain, which runs the deterministic function of the model. -/
  | main
  deriving DecidableEq, Repr

namespace Level

/-- Every level is in the standard order `[parameters, seeds, main]`. -/
theorem mem_standardOrder (l : Level) : l ∈ [parameters, seeds, main] := by
  cases l <;> simp

/-- The standard order lists each level once. -/
theorem standardOrder_nodup : [parameters, seeds, main].Nodup := by decide

end Level

section Levels

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]
variable (Det : Type u) [Category.{v} Det] [MonoidalCategory Det]

/-- The category each level holds: `Det` for the parameters and the main chain, and `M`
for the seeds. -/
def levelChains : Level → Type u
  | .parameters => Det
  | .seeds => M
  | .main => Det

/-- The category structure of the chain of each level. -/
instance levelCategory : ∀ l, Category.{v} (levelChains M Det l)
  | .parameters => inferInstanceAs (Category Det)
  | .seeds => inferInstanceAs (Category M)
  | .main => inferInstanceAs (Category Det)

/-- The monoidal structure of the chain of each level. -/
instance levelMonoidal : ∀ l, MonoidalCategory (levelChains M Det l)
  | .parameters => inferInstanceAs (MonoidalCategory Det)
  | .seeds => inferInstanceAs (MonoidalCategory M)
  | .main => inferInstanceAs (MonoidalCategory Det)

variable {M Det} (ι : Det ⥤ M) [ι.Monoidal]

/-- The functor of each level into the target `M`: the inclusion `ι` for the parameters and
the main chain, and the identity for the seeds. -/
def levelFunctor : ∀ l, levelChains M Det l ⥤ M
  | .parameters => ι
  | .seeds => 𝟭 M
  | .main => ι

/-- The functor of each level is strong monoidal. -/
instance levelFunctorMonoidal : ∀ l, (levelFunctor ι l).Monoidal
  | .parameters => inferInstanceAs ι.Monoidal
  | .seeds => inferInstanceAs (𝟭 M).Monoidal
  | .main => inferInstanceAs ι.Monoidal

/-- The heterogeneous taped category of the standard levels,
$(\mathbf{BS}^{\mathrm{det}}, \hookrightarrow) \boxtimes (\mathbf{BS}, \mathrm{Id})
\boxtimes (\mathbf{BS}^{\mathrm{det}}, \hookrightarrow)$ when `M` is $\mathbf{BS}$. -/
abbrev StandardLevels := HeterogeneousTaped (levelFunctor ι)

/-- The glue of the standard levels into `M`, in the order parameters, seeds, main. The
Markov category is symmetric, so the glue is a strong monoidal functor. -/
def glueStandardLevels [MarkovCategory M] : StandardLevels ι ⥤ M :=
  glueHeterogeneous (levelFunctor ι) .parameters [.seeds, .main] Level.standardOrder_nodup
    Level.mem_standardOrder

/-- The glue of the standard levels is strong monoidal. -/
instance [MarkovCategory M] : (glueStandardLevels ι).Monoidal :=
  inferInstanceAs (glueHeterogeneous (levelFunctor ι) _ _ _ _).Monoidal

/-- The glue sends an object to the product of its parameters, seeds and main chain in `M`. -/
theorem glueStandardLevels_obj [MarkovCategory M] (X : StandardLevels ι) :
    (glueStandardLevels ι).obj X =
      ι.obj (X.chains .parameters) ⊗ ((X.chains .seeds : M) ⊗ ι.obj (X.chains .main)) :=
  rfl

end Levels

section Deterministic

variable (M : Type u) [Category.{v} M] [MonoidalCategory M] [MarkovCategory M]

/-- The deterministic morphisms of a Markov category, those that commute with copying. -/
def deterministicMorphisms : MorphismProperty M := fun _ _ f => Deterministic f

/-- Identities are deterministic, and composites of deterministic morphisms are. -/
instance : (deterministicMorphisms M).IsMultiplicative where
  id_mem X := inferInstanceAs (Deterministic (𝟙 X))
  comp_mem f g hf hg := by
    let : Deterministic f := hf
    let : Deterministic g := hg
    exact inferInstanceAs (Deterministic (f ≫ g))

/-- The deterministic subcategory $\mathbf{BS}^{\mathrm{det}}$ of a Markov category, as a
wide subcategory. Mathlib gives it a category structure. Its monoidal structure needs
`(deterministicMorphisms M).IsMonoidalStable`, which Mathlib does not prove, so the levels
take the deterministic category and its inclusion as parameters. -/
abbrev DeterministicSubcategory := WideSubcategory (deterministicMorphisms M)

/-- The inclusion of the deterministic subcategory, written $\hookrightarrow$ in the
paper. -/
abbrev deterministicInclusion : DeterministicSubcategory M ⥤ M :=
  wideSubcategoryInclusion (deterministicMorphisms M)

end Deterministic

end LeanNCD
