/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:23:46 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Induction
public import CatLib.FusionCategory.TwoSummandAlgebra
public import CatLib.CategoryTheory.Abelian.BasicFiberUniqueness
public import CatLib.FusionCategory.Dimension.Gap

/-! # Uniqueness of the nontrivial connected étale algebra at G₂ level three -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096

section
variable (B : Mon S) (h : IsConnectedEtaleAlgebraObject ℂ B.X)
include h

theorem unit_mult : Module.finrank ℂ (line 0 ⟶ B.X) = 1 :=
  (Linear.homCongr ℂ unitIso (Iso.refl B.X)).finrank_eq.trans h.2

theorem other_mult (i : I) (n : i ≠ 0) (m : i ≠ 5) :
    Module.finrank ℂ (line i ⟶ B.X) = 0 := by
  by_contra w
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero w)
  have e : f ≫ R.θ.hom.app B.X = R.θ.hom.app (line i) ≫ f := R.θ.hom.naturality f
  rw [positiveRibbon.twist_eq_id h,twist,comp_id,Linear.smul_comp] at e
  have e : f = phase i • f := e.trans (congrArg (phase i • ·) (Category.id_comp f))
  have a : phase i = 1 := smul_left_injective ℂ nf (e.symm.trans (one_smul _ _).symm)
  exact n (single n m 0 (by rw [a]; rfl)).symm

theorem etale_dim :
    fusionFPDim ℂ B.X = 1 + Module.finrank ℂ (J ⟶ B.X) * (1+δ) := by
  let _ := SimpleClass.fintype ℂ S
  rw [fusionFPDim_sum_simples,←labels.sum_comp]
  change ∑ i, (Module.finrank ℂ (line i ⟶ B.X) : ℝ) * fusionFPDim ℂ (line i) = _
  simp_rw [fp]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  erw [unit_mult B h,other_mult B h 1 (by decide) (by decide),
    other_mult B h 2 (by decide) (by decide),other_mult B h 3 (by decide) (by decide),
    other_mult B h 4 (by decide) (by decide)]
  norm_num [dim,Matrix.cons_val,J]
  exact .inl rfl

theorem boson_mult (large : 1 < fusionFPDim ℂ B.X) :
    Module.finrank ℂ (J ⟶ B.X) = 1 := by
  let _ := LocalModules.braidedFusion ℂ B.X h
  let _ := (LocalModules.braidedFusion ℂ B.X h).rigid
  have pos := LocalModules.fpDim_pos_of_connectedEtale ℂ h
  have le := one_le_fusionGlobalFPDim ℂ (LocalModules B.X)
  rw [LocalModules.globalFPDim ℂ B.X h nd,le_div_iff₀ (sq_pos_of_pos pos),one_mul,global,
    etale_dim B h] at le
  rw [etale_dim B h] at large
  generalize Module.finrank ℂ (J ⟶ B.X) = n at *
  by_cases z : n = 0
  · subst n; norm_num at large
  by_contra bad
  have a : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have d : 0 < δ := by unfold δ; positivity
  have t := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+2*(1+δ))
    (add_le_add_right (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ 1+δ)) 1) 2
  nlinarith [quadratic]

theorem etale_unique (large : 1 < fusionFPDim ℂ B.X) : Nonempty (B ≅ A₁) := by
  have eq (i : I) : Module.finrank ℂ (line i ⟶ B.X) =
      Module.finrank ℂ (line i ⟶ A₁.X) := by
    by_cases n : i = 0
    · subst i; rw [unit_mult B h,unit_mult A₁ etale]
    by_cases m : i = 5
    · subst i
      exact (boson_mult B h large).trans (boson_mult A₁ etale
        (by rw [algebra_dim]; unfold δ; linarith [Real.sqrt_nonneg 21])).symm
    rw [other_mult B h i n m,other_mult A₁ etale i n m]
  have iso : Nonempty (B.X ≅ A₁.X) := by
    let _ := FusionCategory.projective ℂ B.X
    let _ := FusionCategory.projective ℂ A₁.X
    apply projective_iso_of_finrank_hom_simple ℂ
    intro j
    obtain ⟨i,rfl⟩ := labels.surjective j
    rw [←simple_hom_finrank_swap ℂ (line i) B.X,←simple_hom_finrank_swap ℂ (line i) A₁.X]
    exact eq i
  refine TwoSummandAlgebra.Splitting.nonempty_iso_of_separable ℂ (X:=J) ?_ ?_
    (outgoing 5) iso.some (Iso.refl _) h.1.2 etale.1.2
  · rw [fp,show dim 5 = 1+δ from rfl]; unfold δ; linarith [Real.sqrt_nonneg 21]
  · exact (Linear.homCongr ℂ (Iso.refl _) unitIso.symm).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ (line 0) _).symm.trans (square 0))

theorem etale_dichotomy : Nonempty (Mon.trivial S ≅ B) ∨ Nonempty (B ≅ A₁) := by
  by_cases p : Nonempty (Mon.trivial S ≅ B)
  · exact .inl p
  exact .inr (etale_unique B h (lt_of_lt_of_le (by norm_num : (1:ℝ)<2)
    (two_le_fusionFPDim_of_nontrivial_algebra ℂ B.X h.not_isZero p)))

end
end CatLib.WZW.ExceptionalThree
