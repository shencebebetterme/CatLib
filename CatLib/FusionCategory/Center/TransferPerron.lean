/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:53:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.MultiplicityFree
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionRing.Dimension.Perron

/-! # Perron bound on eigenvalues of arbitrary Grothendieck ring representations -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory
open GrothendieckRing Finset
open scoped Classical
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C

open scoped Matrix
/-- An eigenvalue of an actual object in any complex representation
is bounded in norm by the Frobenius–Perron dimension. -/
theorem eigenvalue_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : GrothendieckRing C →+* Module.End ℂ V)
    (X : C) {s : V} (ns : s ≠ 0) {y : ℂ} (h : T (of X) s = y • s) :
    ‖y‖ ≤ fusionFPDim ℂ X := by
  let B := Module.Free.chooseBasis ℂ V
  obtain ⟨j,hj⟩ : ∃ j, B.repr s j ≠ 0 := by
    by_contra! e
    exact ns (B.repr.injective (by ext j; simp [e]))
  let f := B.coord j
  let w (i : I) := f (T (of i.rep) s)
  have nz : w ≠ 0 := by
    intro hz
    have e := congrFun hz (fusionUnitClass (C := C) ℂ)
    simp only [w,of_iso (fusionUnitClassRepIso ℂ),of_unit,map_one,Module.End.one_apply,
      Pi.zero_apply] at e
    exact hj e
  let A : Matrix (I) (I) ℝ := fun i a => Module.finrank ℂ (a.rep ⟶ i.rep ⊗ X)
  refine norm_eigenvalue_le_of_positive_eigenvector A (fun i a => Nat.cast_nonneg _)
    (fusionFPDim_rep_pos ℂ) ?_ nz ?_
  · ext i
    change (∑ a : I, (Module.finrank ℂ (a.rep ⟶ i.rep ⊗ X) : ℝ) * fusionFPDim ℂ a.rep) =
      fusionFPDim ℂ X * fusionFPDim ℂ i.rep
    rw [← fusionFPDim_sum_simples,fusionFPDim_tensor,mul_comm]
  · ext i
    have z := congrArg (fun a => f (T a s)) (of_eq_sum_simples ℂ (i.rep ⊗ X))
    simp only [of_tensor,map_mul,Module.End.mul_apply,h,map_smul,map_sum,map_nsmul,
      LinearMap.sum_apply,LinearMap.smul_apply,natCast_zsmul,
      ← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul] at z
    simpa only [Matrix.mulVec,dotProduct,Matrix.map_apply,A,Complex.ofReal_natCast,
      Pi.smul_apply,smul_eq_mul,w] using z.symm

end CatLib.InducedUnit
