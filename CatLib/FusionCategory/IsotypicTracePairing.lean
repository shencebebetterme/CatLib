/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:04:40 +08:00
-/
module

public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # The trace-dual basis in EGNO 8.20.3

For a split simple, the positive categorical trace is its ordinary
Schur scalar multiplied by its chosen positive dimension. This identifies
the dual basis for (8.76) and fixes the dimension factor in the projector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open Module CategoryTheory CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- On a simple source the trace pairing is the composition pairing scaled by d⁺(X). -/
theorem quantumTrace_comp_simple {X Z : C} [Simple X] (s : X ≅ (doubleDual C).obj X)
    (f : X ⟶ Z) (g : Z ⟶ X) :
    quantumDimension k ((f ≫ g) ≫ s.hom) = simplePairing k X Z g f * quantumDimension k s.hom := by
  calc _ = quantumDimension k ((simplePairing k X Z g f • 𝟙 X) ≫ s.hom) := by
              rw [simplePairing_apply, simpleScalar_smul_id]
       _ = _ := by
              rw [Linear.smul_comp, Category.id_comp]
              exact (quantumDimensionLinear k X).map_smul _ _

variable {ι : Type*} [Fintype ι] (i : SimpleClass C) {Z : C} (s : i.rep ≅ (doubleDual C).obj i.rep)
variable (b : Basis ι k (i.rep ⟶ Z))

/-- The dual basis relative to the trace pairing, rather than just the scalar pairing. -/
def traceDualBasis (j : ι) : Z ⟶ i.rep := (quantumDimension k s.hom)⁻¹ • projectionOfBasis k i b j

omit [Fintype ι] in
theorem traceDualBasis_pair (f : i.rep ⟶ Z) (j : ι) :
    quantumDimension k ((f ≫ traceDualBasis k i s b j) ≫ s.hom) = b.repr f j := by
  have ne := simple_quantumDimension_ne_zero (X := i.rep) k s
  change (quantumDimensionLinear k i.rep) ((f ≫ _ ) ≫ s.hom) = _
  rw [traceDualBasis, Linear.comp_smul, comp_projectionOfBasis, smul_smul, Linear.smul_comp,
    Category.id_comp, map_smul]
  change (_⁻¹ * _) * quantumDimension k s.hom = _
  field_simp

/-- The projector onto the X-isotypic summand is d⁺(X) times the trace-dual basis sum. -/
theorem isotypicProjector_eq_traceDualBasis :
    (simpleSupportProjector k (· = i)).app Z =
      quantumDimension k s.hom • ∑ j, traceDualBasis k i s b j ≫ b j := by
  rw [← sum_projectionOfBasis k i Z b]
  simp only [traceDualBasis, Linear.smul_comp, ← Finset.smul_sum, smul_smul,
    mul_inv_cancel₀ (simple_quantumDimension_ne_zero (X := i.rep) k s), one_smul]

end CatLib.Semisimple
