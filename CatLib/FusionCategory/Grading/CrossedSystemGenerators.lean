/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:24:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemRegularComparison
public import CatLib.FusionCategory.Grading.CrossedSystemMapCells
public import CatLib.FusionCategory.Grading.CrossedBiequivalence

/-! # The generator presentation of all graded functors from a crossed product -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData.Mapping
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
universe u
variable {k G : Type u} [Field k] [Group G]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [Abelian D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  {S : LinearData k G C} {γ : LinearGrading k D G}
open LinearGrading Category
set_option backward.isDefEq.respectTransparency false

variable (F : S.presentation.Maps γ)

/-- Restrict a tensor functor on pairs to the neutral action and the line actions. -/
def restrictGenerators : S.Mapping γ where
  base := S.generatorBase F.functor
  neutral X := F.preserves ⟨1,X ⊗ S.unitObj⟩
  image := S.generatorImage F.functor
  graded g := by
    have h := F.preserves (show S.Part from (S.lineOp g).run.obj (𝟙_ S.Part))
    change γ.component (g*1) _ at h
    rw [mul_one] at h
    exact h

def generatorCell : Cell F (restrictGenerators F).onPairs where
  iso := S.generatorIso F.functor
  compatible := inferInstanceAs (S.generatorIso F.functor).hom.IsMonoidal

variable (S γ)

instance realizeEquivalence : (realize S γ).IsEquivalence where
  full := (realizeFF S γ).full
  faithful := (realizeFF S γ).faithful
  essSurj := ⟨fun F => ⟨restrictGenerators F,
    ⟨(asIso (show F ⟶ (restrictGenerators F).onPairs from generatorCell F)).symm⟩⟩⟩

instance inductionEquivalence : (induction S γ).IsEquivalence := by
  let : (viaInverse S γ).IsEquivalence := inferInstanceAs
    (realize S γ ⋙ (S.presentation.gradedMapEquivalence γ).inverse).IsEquivalence
  exact Functor.isEquivalence_of_iso ((viaInverse S γ).isoCopyObj induce (compareInverse S γ))

/-- Induction from the generator comparisons, with monoidal isomorphisms
given by the two squares on generators. -/
def generatorEquivalence : S.Mapping γ ≌ S.linearGrading.GradedMaps γ :=
  (induction S γ).asEquivalence

def outerGenerators (X Y : OuterSystem k G) :
    X.action.Mapping Y.realize.grading ≌ (X ⟶ Y) :=
  generatorEquivalence X.action Y.realize.grading

end CatLib.CrossedSystem.LinearData.Mapping
