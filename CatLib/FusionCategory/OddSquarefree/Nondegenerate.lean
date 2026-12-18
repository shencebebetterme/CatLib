/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:09:15 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.OddSymmetry
public import CatLib.FusionCategory.Dimension.BurnsideTransfer
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.Modular.MugerCriterion
public import Mathlib.Data.Nat.Squarefree

/-! # Odd square-free nondegenerate categories are pointed -/

@[expose] public section
noncomputable section
namespace CatLib.OddSquarefree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem simple_square {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) {N : ℕ} (odd : Odd N) (sf : Squarefree N)
    (dim : fusionGlobalFPDim (C := C) ℂ = N) (i : SimpleClass C) :
    fusionFPDim ℂ i.rep ^ 2 = 1 := by
  let := SimpleClass.fintype ℂ C
  have h := isIntegralFusion_of_odd_globalFPDim (C := C) ℂ (n := (N : ℤ))
    (by exact_mod_cast odd) (by exact_mod_cast dim)
  obtain ⟨r,_⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.isWeaklyIntegral ℂ))
  obtain ⟨d,_,e⟩ := h.exists_pos_nat i
  have dv := modular_square_dvd_global r (r.isModular_iff_isMugerNondegenerate.mpr nd)
    (h.isWeaklyIntegral ℂ) (m := d^2) i dim (by rw [e,Nat.cast_pow])
  rw [sq] at dv
  rw [e,Nat.isUnit_iff.mp (sf d dv),Nat.cast_one,one_pow]

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C]

theorem pointed (nd : IsMugerNondegenerate C) {N : ℕ} (odd : Odd N) (sf : Squarefree N)
    (dim : fusionGlobalFPDim (C := C) k = N) : IsPointedTensorCategory (C := C) := by
  obtain ⟨D,c,f,⟨r⟩⟩ := BraidedFusionCategory.exists_complex_form k C
  let := SimpleClass.fintype k C
  apply (pointed_iff_globalFPDim_eq_rank k).mpr
  have d (i : SimpleClass C) : fusionFPDim k i.rep ^ 2 = 1 := by
    rw [r.fpDim]
    exact simple_square (r.nondegenerate_iff.mp nd) odd sf (r.globalFPDim.symm.trans dim) _
  rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
  simp [d]

end CatLib.OddSquarefree
