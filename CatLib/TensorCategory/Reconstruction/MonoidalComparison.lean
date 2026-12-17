/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:28:35 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Bialgebra
public import CatLib.TensorCategory.Reconstruction.ComparisonEquivalence
public import CatLib.TensorCategory.Reconstruction.FiberEquivalence
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal

/-! # Monoidal reconstruction (EGNO 5.2.3)

The reconstructed coproduct and counit are precisely what is needed for the
tensor and unit maps of the original functor to be intertwiners. Forgetting the
action recovers the original monoidal functor, with the identity on each fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

section LeftExact
variable [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]
attribute [local instance] bialgebra

/-- The original unit map intertwines the counit action with the action on the
fiber of the tensor unit. -/
def comparisonUnitIso : 𝟙_ (FiniteModuleRep k (End F)) ≅ (comparison k F).obj (𝟙_ C) :=
  FiniteModuleRep.isoMk (Functor.Monoidal.εIso F) (by
    intro a r
    change unitEquiv k F ((FiniteModuleRep.unit k (End F)).ρ a r) =
      (a.asHom.app (𝟙_ C)).hom (unitEquiv k F r)
    rw [FiniteModuleRep.unit_ρ_apply, app_unit]
    exact map_smul (unitEquiv k F) (counit k F a) r)

/-- The tensor comparison intertwines the coproduct action with evaluation on
the tensor product. It suffices to verify this on pure tensors. -/
theorem comparison_tensor_comm (X Y : C) (a : End F) (t : F.obj X ⊗[k] F.obj Y) :
    (μ F X Y).hom (((comparison k F).obj X ⊗ (comparison k F).obj Y).ρ a t) =
      (a.asHom.app (X ⊗ Y)).hom ((μ F X Y).hom t) := by
  let M := (comparison k F).obj X ⊗ (comparison k F).obj Y
  suffices h : (μ F X Y).hom ∘ₗ M.ρ a = (a.asHom.app (X ⊗ Y)).hom ∘ₗ (μ F X Y).hom from
    LinearMap.congr_fun h t
  refine TensorProduct.ext' fun x y => ?_
  have h := FiniteModuleRep.tensor_ρ_apply_tmul ((comparison k F).obj X)
    ((comparison k F).obj Y) a x y
  refine (congrArg (μ F X Y).hom (h.trans (comul_apply k F a x y))).trans ?_
  exact (Functor.Monoidal.μIso F X Y).toLinearEquiv.apply_symm_apply _

/-- Lift the tensorator of the fiber functor to representations. -/
def comparisonTensorIso (X Y : C) :
    (comparison k F).obj X ⊗ (comparison k F).obj Y ≅ (comparison k F).obj (X ⊗ Y) :=
  FiniteModuleRep.isoMk (Functor.Monoidal.μIso F X Y) (comparison_tensor_comm k F X Y)

/-- The coherence diagrams reduce to those of the given functor on forgetting
the action. -/
@[instance_reducible] def comparisonMonoidal : (comparison k F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := comparisonUnitIso k F
    μIso := comparisonTensorIso k F
    μIso_hom_natural_left := fun f X =>
      FiniteModuleRep.hom_ext (μ_natural_left F f X)
    μIso_hom_natural_right := fun X f =>
      FiniteModuleRep.hom_ext (μ_natural_right F X f)
    associativity := fun X Y Z =>
      FiniteModuleRep.hom_ext (Functor.LaxMonoidal.associativity F X Y Z)
    left_unitality := fun X => FiniteModuleRep.hom_ext (left_unitality F X)
    right_unitality := fun X => FiniteModuleRep.hom_ext (right_unitality F X) }

attribute [local instance] comparisonMonoidal

/-- Forgetting the lifted unit comparison gives the original unit map. -/
@[simp] theorem comparison_ε_hom : (ε (comparison k F)).hom = ε F := rfl

/-- Forgetting the lifted tensor comparison gives the original tensorator. -/
@[simp] theorem comparison_μ_hom (X Y : C) :
    (μ (comparison k F) X Y).hom = μ F X Y := rfl

/-- The identity on each fiber also respects the tensorator and unit map. -/
theorem comparison_forget_monoidallyIsomorphic :
    MonoidallyIsomorphic F (comparison k F ⋙ FiniteModuleRep.forget k (End F)) := by
  refine ⟨Iso.refl F, ⟨?_, ?_⟩⟩
  · change ε F ≫ 𝟙 _ = 𝟙 _ ≫ ε F
    simp
  · intro X Y
    change μ F X Y ≫ 𝟙 _ = (𝟙 (F.obj X) ⊗ₘ 𝟙 (F.obj Y)) ≫ 𝟙 _ ≫ μ F X Y
    simp

end LeftExact

/-- EGNO 5.2.3, reconstruction from a fiber functor. The equivalence is linear,
strong monoidal and equipped with a monoidal identification over vector spaces. -/
theorem reconstruction (h : IsFiberFunctor k F) :
    letI := ofFiberFunctor k F h
    FiberEquivalent k F (FiniteModuleRep.forget k (End F)) := by
  let := h.linear
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  let := h.faithful
  let := h.finite
  let := F.additive_of_preserves_binary_products
  let := comparison_isEquivalence k F
  exact ⟨(comparison k F).asEquivalence, comparison_linear k F, comparisonMonoidal k F,
    comparison_forget_monoidallyIsomorphic k F⟩

end CatLib.FiberEnd
