/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:18:05 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.Models.FiniteVectorSpaces
public import CatLib.TensorCategory.RightExactTensorFunctor

/-! # A finite-dimensional target for a symmetric fiber functor

Restrict the codomain of a braided fiber functor to the full subcategory of
finite-dimensional vector spaces, retaining its braiding and its exact
tensor structure. For EGNO 9.10.13 over ℂ, the ground field itself can thus be
taken as the commutative coefficient algebra.
-/

@[expose] public section
noncomputable section

namespace CatLib.IsFiberFunctor
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {F : C ⥤ ModuleCat.{u} k} [F.Braided] (h : IsFiberFunctor k F)

/-- The same fiber functor with its finite-dimensional values bundled. -/
def finiteTarget : C ⥤ FGModuleCat.{u} k where
  obj X := ⟨F.obj X, h.finite X⟩
  map f := InducedCategory.homMk (F.map f)
  map_id X := InducedCategory.hom_ext (F.map_id X)
  map_comp f g := InducedCategory.hom_ext (F.map_comp f g)

instance : h.finiteTarget.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := InducedCategory.isoMk (Functor.Monoidal.εIso F)
  μIso := fun X Y => InducedCategory.isoMk (Functor.Monoidal.μIso F X Y)
  μIso_hom_natural_left := fun f X => InducedCategory.hom_ext (μ_natural_left F f X)
  μIso_hom_natural_right := fun X f => InducedCategory.hom_ext (μ_natural_right F X f)
  associativity := fun X Y Z => InducedCategory.hom_ext (associativity F X Y Z)
  left_unitality := fun X => InducedCategory.hom_ext (left_unitality F X)
  right_unitality := fun X => InducedCategory.hom_ext (right_unitality F X) }

instance : h.finiteTarget.Braided where
  braided X Y := InducedCategory.hom_ext (Functor.LaxBraided.braided (F := F) X Y)

instance : h.finiteTarget.Linear k := by
  let := h.linear
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  exact { map_smul := fun {_ _} f r => InducedCategory.hom_ext (F.map_smul (R := k) r f) }

instance : h.finiteTarget.Additive := by
  let := h.preservesFiniteLimits
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨fun {_ _ _ _} => InducedCategory.hom_ext F.map_add⟩

end CatLib.IsFiberFunctor

namespace CatLib
open CategoryTheory MonoidalCategory
open scoped FiniteVectorSpaces
open FusionCenter

/-- The free ranks are the symmetric dimensions, and all the tensor comparisons
belong to the category of finite free modules. -/
theorem exists_braided_finiteFree_of_positive {C : Type*} [Category* C] [FusionCategory ℂ C]
    [SymmetricCategory C] (positive : IsPositiveSymmetric C) :
    ∃ (F : C ⥤ FGModuleCat.{0} ℂ) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ),
      IsTensorFunctor ℂ F ∧ ∀ X, symmetricDimension ℂ X = Module.finrank ℂ (F.obj X) := by
  obtain ⟨G, _, h⟩ := positive.isTannakian
  let : FusionCategory ℂ (FGModuleCat.{0} ℂ) := FusionCategory.ofExisting ℂ _
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple (𝟙_ (FGModuleCat.{0} ℂ)) := FusionCategory.simpleUnit ℂ
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple ℂ) X
  let : Limits.PreservesFiniteColimits h.finiteTarget := (exact_of_all_projective h.finiteTarget).2
  exact ⟨h.finiteTarget, inferInstance, inferInstance, inferInstance,
    isTensorFunctor_of_rightExactMonoidal ℂ _ (Simple.not_isZero _), h.symmetricDimension_eq_finrank⟩

end CatLib
