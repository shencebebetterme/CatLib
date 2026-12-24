/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:09:17 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Evaluation
public import CatLib.CategoryTheory.Monoidal.SumOfUnits
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Evaluation on finite sums of units
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MonoidalCategory
universe w
variable (k : Type*) [CommRing k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C]
  [Linear k C] (F : C ⥤ ModuleCat.{w} k) [F.Additive] [F.Linear k]
  [HasFiniteBiproducts C] {X : C}
open scoped TensorProduct
namespace LinearEvaluation

variable (s : Function.Surjective (algebraMap k (End (𝟙_ C))))

include s in
theorem bijective_units (t : IsSumOfTensorUnits X) :
    Function.Bijective (applyHom k F (𝟙_ C) X) := by
  obtain ⟨n, ⟨e⟩⟩ := t
  let L := fun _ : Fin n => 𝟙_ C
  refine bijective k F (fun i => e.hom ≫ biproduct.π L i)
    (fun i => biproduct.ι L i ≫ e.inv) ?_ ?_
  · simp only [assoc, ← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π L _), ← Preadditive.sum_comp]
    rw [biproduct.total, id_comp, e.hom_inv_id]
  · intro f
    obtain ⟨c, hc⟩ := s (End.of f)
    exact ⟨c,(congrArg End.asHom hc).symm⟩

/-- The linear equivalence whose forward map is independent of a
decomposition of `X`. -/
def units (t : IsSumOfTensorUnits X) :
    F.obj (𝟙_ C) ⊗[k] (𝟙_ C ⟶ X) ≃ₗ[k] F.obj X :=
  LinearEquiv.ofBijective _ (bijective_units k F s t)

theorem units_apply (t : IsSumOfTensorUnits X) (v : F.obj (𝟙_ C)) (f : 𝟙_ C ⟶ X) :
    units k F s t (v ⊗ₜ[k] f) = F.map f v := rfl

end LinearEvaluation

end CatLib
