/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:06:44 +08:00
-/
module

public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.UnitScalar
public import CatLib.CategoryTheory.Dagger.AdmitsNorm
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import CatLib.FusionCategory.Unitarity.Linear
import CatLib.FusionCategory.Unitarity.Lifting.SemisimpleCStarBridge

/-! # Positive daggers and C*-structures on fusion categories

CatLib includes Banach norms in its C*-structure. The other model only
records algebraic positivity. A matrix representation on the spaces of
morphisms from simples supplies the missing operator norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C]

/-- The algebraic unitary fusion axioms before choosing a braiding. -/
theorem isUnitaryFusion [UnitaryFusionCategory C] :
    letI := AdmitsFusion.ofExisting ℂ C
    CatLib.TensorCategory.IsUnitaryFusion C := by
  let := AdmitsFusion.ofExisting ℂ C
  exact { toPositiveDagger := inferInstance, toUnitaryMonoidalCategory := inferInstance }

theorem isUnitaryBraided [UnitaryFusionCategory C] [BraidedCategory C] :
    letI := AdmitsFusion.ofExisting ℂ C
    CatLib.TensorCategory.IsUnitaryBraidedFusion C := by
  let := AdmitsFusion.ofExisting ℂ C
  exact { isUnitaryFusion C with dagger_braiding := Unitary.automatic_braiding }

section ToCatLib
variable [Preadditive C] [Linear ℂ C] [CatLib.DaggerCategory C] [DaggerLinear C]
variable [MonoidalCategory C] [CatLib.AdmitsFusion ℂ C] [CatLib.TensorCategory.IsUnitaryFusion C]

/-- Complete the given positive dagger, keeping the category, tensor product,
morphisms and dagger fixed. -/
theorem exists_cstar :
    ∃ c : CStarCategory C, c.toDaggerCategory = (inferInstance : DaggerCategory C) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := C)
  let := CatLib.TensorCategory.IsSemisimpleCStarCategory.of_isCStarCat C
  exact AdmitsCStarNorm.exists_compatible

theorem exists_unitary :
    ∃ c : CStarCategory C, @UnitaryMonoidalCategory C _ _ c.toDaggerCategory := by
  obtain ⟨c,h⟩ := exists_cstar C
  refine ⟨c, ?_⟩
  rw [h]
  infer_instance

end ToCatLib
end CatLib.QuantumTopology
