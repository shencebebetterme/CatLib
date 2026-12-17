/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:09:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.Basic
public import CatLib.TensorCategory.Reconstruction.Weak.Coalgebra
public import CatLib.TensorCategory.Reconstruction.Weak.Actions

/-! # Source and target for the reconstructed coalgebra

The target acts by multiplying on the left by a₁(ε(1)), while the source
pairs the right coaction against η ∘ a₁. Here a₁ denotes the component of
a at the tensor unit. See McCurdy, *Graphical Methods for Tannaka Duality*,
§4.2.1, Fig. 4, and EGNO (7.92).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]
    [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

attribute [local instance] coalgebra

/-- The target counital map, evaluated on one fiber. -/
theorem target_app (a : End F) (X : C) :
    (WeakBialgebra.target k (End F) a).asHom.app X =
      leftAction F (ε F ≫ a.asHom.app (𝟙_ C)) X := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have eval (t : End F ⊗[k] End F) :
      endEvaluation F X x (TensorProduct.lid k (End F)
        ((counit k F).rTensor (End F) (t * (a ⊗ₜ[k] 1)))) =
      (η F ▷ F.obj X ≫ (λ_ (F.obj X)).hom).hom
        (TensorProduct.map (endEvaluation F _ ((ε F ≫ a.asHom.app (𝟙_ C)).hom 1))
          (endEvaluation F X x) t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [add_mul, map_add, hu, hv]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, TensorProduct.map_tmul]
      rfl
  change endEvaluation F X x (TensorProduct.lid k (End F)
    ((counit k F).rTensor (End F) (comul k F 1 * (a ⊗ₜ[k] 1)))) = _
  rw [eval, comul_apply, leftAction, ← Functor.OplaxMonoidal.left_unitality_hom]
  rfl

/-- The source counital map, evaluated on one fiber. -/
theorem source_app (a : End F) (X : C) :
    (WeakBialgebra.source k (End F) a).asHom.app X =
      rightCoaction F (a.asHom.app (𝟙_ C) ≫ η F) X := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have eval (t : End F ⊗[k] End F) :
      endEvaluation F X x (TensorProduct.rid k (End F)
        ((counit k F).lTensor (End F) ((1 ⊗ₜ[k] a) * t))) =
      (F.obj X ◁ (a.asHom.app (𝟙_ C) ≫ η F) ≫ (ρ_ (F.obj X)).hom).hom
        (TensorProduct.map (endEvaluation F X x) (endEvaluation F _ ((ε F).hom 1)) t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [mul_add, map_add, hu, hv]
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, TensorProduct.map_tmul]
      rfl
  change endEvaluation F X x (TensorProduct.rid k (End F)
    ((counit k F).lTensor (End F) ((1 ⊗ₜ[k] a) * comul k F 1))) = _
  rw [eval, comul_apply, rightCoaction, ← Functor.LaxMonoidal.right_unitality_inv]
  rfl

end CatLib.FiberEnd.Weak
