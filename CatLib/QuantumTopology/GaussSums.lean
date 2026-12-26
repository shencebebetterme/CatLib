/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:10:06 +08:00
-/
module

public import CatLib.QuantumTopology.RibbonMatrix
public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.TensorCategory.GaussSum.Laws

/-! # Reindexing Gauss sums and changing chosen duals

Both signs use the canonical equivalence between simple classes. The
modularity comparison applies to the same twist with two choices of duals.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section Rigidity
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C]

theorem sMatrix_eq_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @CatLib.TensorCategory.sMatrix k _ C _ _ _ _ _ r₁ θ = @CatLib.TensorCategory.sMatrix k _ C _ _ _ _ _ r₂ θ := by
  ext i j
  unfold CatLib.TensorCategory.sMatrix CatLib.TensorCategory.sPairing
  rw [CatLib.TensorCategory.ribbonTrace_eq_of_rightRigid r₁ r₂]

theorem isModular_iff_of_rightRigid (r₁ r₂ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C) :
    @CatLib.TensorCategory.IsModular k _ C _ _ _ _ _ r₁ θ ↔ @CatLib.TensorCategory.IsModular k _ C _ _ _ _ _ r₂ θ := by
  unfold CatLib.TensorCategory.IsModular
  rw [CatLib.TensorCategory.isPremodular_iff_of_rightRigid k r₁ r₂, sMatrix_eq_of_rightRigid k r₁ r₂]
end Rigidity

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

theorem gaussSum (ε : ℤˣ) :
    CatLib.TensorCategory.gaussSum k r.θ ε =
      ∑ i : SimpleClass C, twistScalar k r i ^ (ε : ℤ) * ribbonSimpleDimensionOver k r i ^ 2 := by
  rw [(r.premodular k).gaussSum_eq_sum_of_complete k (fun i : SimpleClass C => i.rep)
    (by
      rintro i j ⟨e⟩
      exact SimpleClass.eq_of_iso e) _ ε]
  · exact Finset.sum_congr rfl fun i _ => by rw [dimension, twist]
  · intro X hX
    exact ⟨SimpleClass.of X, ⟨(SimpleClass.repOfIso X).symm⟩⟩

theorem gaussSum_one : CatLib.TensorCategory.gaussSum k r.θ 1 = positiveGaussSum k r := by
  rw [gaussSum]
  simp only [Units.val_one, zpow_one]
  rfl

theorem gaussSum_neg_one : CatLib.TensorCategory.gaussSum k r.θ (-1) = negativeGaussSum k r := by
  rw [gaussSum]
  simp only [Units.val_neg, Units.val_one, zpow_neg_one]

end CatLib.QuantumTopology
