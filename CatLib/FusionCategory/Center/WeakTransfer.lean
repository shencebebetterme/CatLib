/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:25:17 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferLines
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.FusionCategory.Dimension.SphericalPerron

/-! # Frobenius–Perron dimensions of the character summands of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.Line
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {p : PivotalStructure C} {b : SimpleClass (Center C)} {χ : GrothendieckRing C →+* ℂ}
    (line : Line p b χ)
include line

theorem dimension (hs : p.IsSpherical) :
    pivotalDimension ℂ p b.rep.1 =
      (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) / dualCodegree χ := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨f,hf⟩ := character_constituent_lines p hs (fun _ : Unit => χ)
    (by intro i j _; rfl)
  obtain ⟨v,w,t⟩ := hf ()
  have he := line_of_transfer p (f ()).val ((vacuum_induction _).symm.trans t) χ w
  rw [line.constituent hs he]
  exact v

/-- Weak integrality allows any spherical pivot. The character summand has
positive dimension even when some other simple dimensions are negative. -/
theorem weak_dimension (hs : p.IsSpherical) (weak : IsWeaklyIntegralFusion (C:=C) ℂ) :
    pivotalDimension ℂ p b.rep.1 = (fusionFPDim ℂ b.rep.1 : ℂ) ∧
    (fusionFPDim ℂ b.rep.1 : ℂ) = (fusionGlobalFPDim (C:=C) ℂ : ℂ) / dualCodegree χ := by
  have a (i : SimpleClass C) : pivotalDimension ℂ p i.rep ^ 2 =
      (fusionFPDim ℂ i.rep : ℂ)^2 := by
    rw [← norm_pivotalDimension_eq_of_weaklyIntegral p hs weak i, ← Complex.ofReal_pow,
      Complex.sq_norm, Complex.normSq_eq_conj_mul_self, sphericalDimension_real p hs, sq]
  have e := line.dimension hs
  simp_rw [a] at e
  have eq : (∑ i : SimpleClass C, (fusionFPDim ℂ i.rep : ℂ)^2) =
      (fusionGlobalFPDim (C:=C) ℂ : ℂ) := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
    simp only [Equiv.refl_apply,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [eq] at e
  have cw : IsWeaklyIntegralFusion (C:=Center C) ℂ := by
    obtain ⟨m,val⟩ := weak
    exact ⟨m^2,by rw [globalFPDim_center_of_fusion,val,Int.cast_pow]⟩
  let := SimpleClass.fintype ℂ (Center C)
  have norm := norm_pivotalDimension_eq_of_weaklyIntegral (centerPivotal p)
    (centerPivotal_spherical hs) cw b
  rw [pivotalDimension_centerPivotal,← fpDim_center_underlying,e] at norm
  have dc : dualCodegree χ = ((dualCodegree χ).re : ℂ) := by
    rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
  have q : (fusionFPDim ℂ b.rep.1 : ℂ) = (fusionGlobalFPDim (C:=C) ℂ : ℂ) / dualCodegree χ := by
    rw [← norm,dc,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (fusionGlobalFPDim_pos (C:=C)).le (dualCodegree_positive χ).le)]
  exact ⟨e.trans q.symm,q⟩

end CatLib.InducedUnit.Line
