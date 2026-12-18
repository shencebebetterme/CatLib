/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:46:19 +08:00
-/
module

public import CatLib.NumberTheory.AbsoluteNorm
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionRing.Dimension.GeneratorField
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Sphericalization.IntrinsicCompositum
public import CatLib.FusionCategory.Sphericalization.CharacterCodegrees
public import CatLib.FusionCategory.Dimension.TotalPositivity

/-! # Rank and Perron bounds in terms of the absolute norm -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)

theorem dimension_bounds :
    degree (categoricalDimOfIso ℂ s) ≤ Fintype.card (SimpleClass C) ∧
    Fintype.card (SimpleClass C) ^ degree (categoricalDimOfIso ℂ s) ≤
      absNorm (categoricalDimOfIso ℂ s) := by
  refine ⟨(degree_finrank (intrinsicDimension_isIntegral s)).trans_le
    (intrinsicDegree_le_rank s),?_⟩
  let : Nonempty (SimpleClass C) := ⟨fusionUnitClass ℂ⟩
  let := dimensionField_finite C
  have mem (i : SimpleClass C) : squaredNormOfIso ℂ (s i) ∈ dimensionField C := by
    rw [squaredNormOfIso_independent ℂ (s i) (BalancedCover.comparison.app i.rep),
      squaredNorm_of_balanced ℂ (BalancedCover.balanced_simple i.rep)]
    exact pow_mem (IntermediateField.subset_adjoin ℚ (Set.range (simpleDimension C)) ⟨i,rfl⟩) 2
  let x (i : SimpleClass C) : dimensionField C := ⟨_,mem i⟩
  have e : categoricalDimOfIso ℂ s = (dimensionField C).val (∑ i, x i) := by
    rw [map_sum]
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [e]
  exact rank_bound x (fun i => (squaredNormOfIso_totallyPositive ℂ s i).2)
    (fun i σ => squaredNorm_conjugate_positive s σ i)

theorem rank_le_norm :
    Fintype.card (SimpleClass C) ≤ absNorm (categoricalDimOfIso ℂ s) :=
  (Nat.le_self_pow (minpoly.natDegree_pos (intrinsicDimension_isIntegral s)).ne' _).trans
    (dimension_bounds s).2

theorem fp_conjugate (σ : ℂ ≃ₐ[ℚ] ℂ) :
    1 ≤ ‖σ (fusionGlobalFPDim (C := C) ℂ : ℂ)‖ := by
  let v (i : SimpleClass C) := σ (fusionFPDim ℂ i.rep : ℂ)
  have real (i) : ((v i).re : ℂ) = v i := by
    apply Complex.conj_eq_iff_re.mp
    unfold v
    rw [fusionFPDim_eq_basedRing]
    exact (fusionBasedRingData ℂ).fpDim_totallyReal (fusionBasedRingData_isFusion ℂ).2 σ _
  have e : σ (fusionGlobalFPDim (C := C) ℂ : ℂ) =
      ((∑ i, (v i).re ^ 2 : ℝ):ℂ) := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))]
    simp only [Equiv.refl_apply,Complex.ofReal_sum,Complex.ofReal_pow,map_sum,map_pow,real]
    rfl
  rw [e,Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (v i).re ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (fusionUnitClass ℂ)))
  simp [v,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)]

theorem dimension_div_perron :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := Complex.ofRealHom.comp χ
  have eq : CharacterProjector.dualCodegree ψ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [CharacterProjector.dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  rw [← eq]
  exact intrinsicDimension_div_ordinaryCodegree s ψ

/-- Every Perron conjugate is at least one in absolute value. Divisibility in the
lifted dimension field therefore turns a norm bound into a Perron bound. -/
theorem perron_bound {m : ℕ} (bound : absNorm (categoricalDimOfIso ℂ s) ≤ m) :
    fusionGlobalFPDim (C := C) ℂ ≤ (m:ℝ)^m := by
  let K := dimensionField C
  let : FiniteDimensional ℚ K := dimensionField_finite C
  let D := categoricalDimOfIso ℂ s
  let x : K := ⟨D,intrinsicField_le s (IntermediateField.mem_adjoin_simple_self ℚ D)⟩
  let y : K := ⟨_,globalFPDim_mem_dimensionField (C := C)⟩
  have ix : IsIntegral ℤ (x:ℂ) := intrinsicDimension_isIntegral s
  have nx : x ≠ 0 := fun e => categoricalDimOfIso_ne_zero ℂ s (congrArg Subtype.val e)
  have ny : y ≠ 0 := by
    intro e
    have ne := fp_conjugate (C := C) (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)
    change 1 ≤ ‖(y:ℂ)‖ at ne
    norm_num [e] at ne
  have div : IsIntegral ℤ (x/y) := (isIntegral_algebraMap_iff (B := ℂ)).mp (dimension_div_perron s)
  have hr : Module.finrank ℚ K ≤ m := (dimensionField_degree_le_rank C).trans
    ((rank_le_norm s).trans bound)
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).trans_le hr
  have big := one_le_abs_fieldNorm nx ((isIntegral_algebraMap_iff (B := ℂ)).mp ix)
  calc
    _ ≤ ‖(y:ℂ)‖ := le_trans (le_abs_self _) (by rw [Complex.norm_real,Real.norm_eq_abs])
    _ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ y)‖ := le_abs_fieldNorm_of_conjugates y (fp_conjugate (C:=C))
    _ ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ x)‖ := abs_fieldNorm_le_of_integral_div ny nx div
    _ ≤ _ ^ degree (x:ℂ) := le_self_pow₀ big (minpoly.natDegree_pos ix).ne'
    _ = (absNorm (x:ℂ):ℝ)^Module.finrank ℚ K := fieldNorm_pow x ix
    _ ≤ (m:ℝ)^Module.finrank ℚ K := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show absNorm (x:ℂ) ≤ m from bound)) _
    _ ≤ _ := pow_le_pow_right₀ hm hr

def coefficient (x : ℂ) (j : ℕ) : ℕ :=
  ((minpoly ℤ x).coeff (degree x - j)).natAbs

/-- Even a bound on a single nonleading coefficient suffices, with variable index. -/
theorem coefficient_bound {j m : ℕ} (hj : 1 ≤ j)
    (jd : j ≤ degree (categoricalDimOfIso ℂ s)) (hm : 0 < m)
    (pos : 0 < coefficient (categoricalDimOfIso ℂ s) j)
    (bound : coefficient (categoricalDimOfIso ℂ s) j ≤ m) :
    absNorm (categoricalDimOfIso ℂ s) ≤ m^m := by
  let D := categoricalDimOfIso ℂ s
  have dvd : absNorm D ^ j ∣ coefficient D j ^ degree D := by
    unfold absNorm coefficient
    rw [← Int.natAbs_pow,← Int.natAbs_pow,Int.natAbs_dvd_natAbs]
    exact intrinsicDimension_ostrik s j hj jd
  have h : absNorm D ≤ m ^ degree D := by
    exact (Nat.le_self_pow (by omega : j ≠ 0) _).trans
      ((Nat.le_of_dvd (pow_pos pos _) dvd).trans (Nat.pow_le_pow_left bound _))
  have le : degree D ≤ m := by
    apply (dimension_bounds s).1.trans
    exact (Nat.pow_le_pow_iff_left (show degree D ≠ 0 from (minpoly.natDegree_pos (intrinsicDimension_isIntegral s)).ne')).mp
      ((dimension_bounds s).2.trans h)
  exact h.trans (Nat.pow_le_pow_right hm le)

end CatLib.Codegree
