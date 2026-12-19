/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:40:43 +08:00
-/
module

public import CatLib.TensorCategory.ScalarDuality
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # A rigid finite category is its finite vector dual -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Functor Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
set_option backward.isDefEq.respectTransparency false

variable [FiniteAbelianCategory k C]

variable (C) in
/-- Pairing with X defines the finite vector dual object b ↦ Hom(b ⊗ X,𝟙)*. -/
def scalarFunctor : C ⥤ FiniteVectorDual k C :=
  (finiteValues k C).lift
    ((rightExactLinear k C (ModuleCat.{v} k)).lift (scalar k C) (scalar_right k))
    (fun X b => inferInstanceAs (FiniteDimensional k (Module.Dual k (b ⊗ X ⟶ 𝟙_ C))))

variable (C) in
instance scalar_equivalence : (scalarFunctor k C).IsEquivalence where
  faithful := ⟨fun h => (scalar k C).map_injective (congrArg
    (fun s => InducedCategory.Hom.hom (InducedCategory.Hom.hom s)) h)⟩
  full := by
    constructor
    intro X Y f
    obtain ⟨g,h⟩ := (scalar_bijective k X Y).surjective f.hom.hom
    exact ⟨g,ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ h)⟩
  essSurj := by
    constructor
    intro F
    obtain ⟨X,⟨e⟩⟩ := scalar_exists k F.obj.obj F.obj.property F.property
    exact ⟨X,⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)⟩⟩

variable {M : Type*} [Category* M]

/-- Represent a family of vector-valued functors functorially. -/
theorem scalar_family (V : M ⥤ C ⥤ ModuleCat.{v} k)
    (ex : ∀ m, rightExactLinear k C (ModuleCat.{v} k) (V.obj m))
    (fin : ∀ m b, Module.Finite k ((V.obj m).obj b)) :
    ∃ F : M ⥤ C, Nonempty (F ⋙ scalar k C ≅ V) := by
  let W := (finiteValues k C).lift ((rightExactLinear k C (ModuleCat.{v} k)).lift V ex) fin
  let R := (scalarFunctor k C).asEquivalence
  let U := (finiteValues k C).ι ⋙ (rightExactLinear k C (ModuleCat.{v} k)).ι
  refine ⟨W ⋙ R.inverse,⟨?_⟩⟩
  exact isoWhiskerRight (isoWhiskerLeft W R.counitIso) U

variable [Abelian M] [Linear k M]

/-- Right exactness and linearity of a family can be tested after
scalar pairing against all objects. -/
theorem scalar_reflects (F : M ⥤ C)
    (h : ∀ b, rightExactLinear k M (ModuleCat.{v} k) (F ⋙ tensorLeft b ⋙ probe k (𝟙_ C))) :
    rightExactLinear k M C F := by
  have : PreservesFiniteColimits (F ⋙ scalar k C) :=
    preservesFiniteColimits_of_evaluation _ fun b => (h b).1
  refine ⟨preservesFiniteColimits_of_reflects_of_preserves F (scalar k C),?_⟩
  constructor
  intro X Y f r
  apply (scalar k C).map_injective
  ext b : 2
  change (tensorLeft b ⋙ probe k (𝟙_ C)).map (F.map (r • f)) =
    (tensorLeft b ⋙ probe k (𝟙_ C)).map (r • F.map f)
  exact ((h b).2.map_smul f r).trans (((scalar_left k b).2.map_smul _ r).symm)
end CatLib.FiniteVectorDual
