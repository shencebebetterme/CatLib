/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:00:37 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.TwicePrime
public import CatLib.FusionCategory.Grading.TwoPrimeCentralizer
public import CatLib.FusionCategory.Grading.TambaraYamagamiSplitting

/-! # The pointed part and proper subcategories in dimension twice an odd prime -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "B" => invertibles ℂ C
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
variable {q : ℕ} (prime : q.Prime) (large : 2 < q)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((2*q : ℕ) : ℝ))
include prime large dim

theorem nonunit_degree (i : L) (ni : ¬ IsTensorInvertible i.rep) :
    fusionFPDim ℂ i.rep = 2 := by
  have h := integral_twice_prime prime large dim
  obtain ⟨a,pos,e⟩ := h.exists_pos_nat i
  have dv := h.simple_dimension_dvd dim i e
  have lt : a < q := by
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at dim
    have b := Finset.single_le_sum (f := fun j : L => fusionFPDim ℂ j.rep ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [Equiv.refl_apply] at dim
    rw [e,dim] at b
    have : a^2 ≤ 2*q := by exact_mod_cast b
    nlinarith
  have ne : a ≠ 1 := fun h => ni (tensorInvertible_of_fusionFPDim_sq ℂ i (by simp [e,h]))
  have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos lt)
  rw [e,((Nat.dvd_prime Nat.prime_two).mp
    (cop.symm.dvd_of_dvd_mul_right dv)).resolve_left ne,Nat.cast_ofNat]

theorem two_units (np : ¬ IsPointedTensorCategory (C := C)) : (B).fpDim = 2 := by
  have h := integral_twice_prime prime large dim
  obtain ⟨n,nz,eq⟩ := ((B).integral_of_ambient h).globalFPDim_nat
  change (B).fpDim = n at eq
  have dv : n ∣ 2*q := dvd_of_integral_natCast_div (K := ℝ) nz
    (by simpa only [fpIndex,dim,eq] using (B).fpIndex_isIntegral)
  have ne : (B) ≠ ⊤ := by
    intro e
    apply np
    intro X _
    have a : (B).mem (SimpleClass.of X) := by rw [e]; trivial
    exact (show IsTensorInvertible _ from a).of_iso (SimpleClass.repOfIso X)
  have lt := strictMono_fpDim (lt_top_iff_ne_top.mpr ne)
  rw [fpDim_top,dim,eq] at lt
  have size : n < 2*q := by exact_mod_cast lt
  let s := Finset.univ.filter fun i => ¬ (B).mem i
  have sum : (n:ℝ) + s.card*4 = ((2*q : ℕ) : ℝ) := by
    have a : ∑ i ∈ s, fusionFPDim ℂ i.rep ^ 2 = (s.card:ℝ)*4 := by
      rw [Finset.sum_congr rfl (g := fun _ => (4:ℝ)) (fun i hi => by
        rw [nonunit_degree prime large dim i (Finset.mem_filter.mp hi).2]; norm_num)]
      simp
    rw [← eq,fpDim_eq_sum,← a,Finset.sum_filter_add_sum_filter_not]
    exact (fusionGlobalFPDim_numbering ℂ (Equiv.refl L)).symm.trans dim
  have val : n + s.card*4 = 2*q := by exact_mod_cast sum
  obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := by exact ⟨n/2,by omega⟩
  have md : m ∣ q := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp dv
  have one := (Nat.dvd_prime prime).mp md
  rw [eq,show 2*m = 2 by omega,Nat.cast_ofNat]

theorem proper_le_units (S : ClosedSimpleClasses ℂ C) (ne : S ≠ ⊤) :
    S ≤ (B) := by
  have h := S.integral_of_ambient (integral_twice_prime prime large dim)
  obtain ⟨n,nz,eq⟩ := h.globalFPDim_nat
  change S.fpDim = n at eq
  have dv : n ∣ 2*q := dvd_of_integral_natCast_div (K := ℝ) nz
    (by simpa only [fpIndex,dim,eq] using S.fpIndex_isIntegral)
  have lt := strictMono_fpDim (lt_top_iff_ne_top.mpr ne)
  rw [fpDim_top,dim,eq] at lt
  have size : n < 2*q := by exact_mod_cast lt
  apply S.pointed_iff_le_invertibles.mp
  by_cases sm : n ≤ 2
  · exact h.pointed_of_small (show S.fpDim < 4 by rw [eq]; exact_mod_cast (by omega : n < 4))
  have d : q ∣ n := by
    by_contra no
    have d2 := (prime.coprime_iff_not_dvd.mpr no).symm.dvd_of_dvd_mul_right dv
    have := Nat.le_of_dvd (by decide : 0 < 2) d2
    omega
  have en : n = q := by
    obtain ⟨a,rfl⟩ := d
    have lt' : a < 2 := by rw [mul_comm] at size; exact lt_of_mul_lt_mul_right size (by omega)
    have ha : a ≠ 0 := by rintro rfl; simp at nz
    have : a = 1 := by omega
    rw [this,mul_one]
  rw [en] at eq
  let := SimpleClass.fintype ℂ S.Category
  exact FusionGrading.pointed_of_prime_globalFPDim prime eq

end CatLib.SmallGlobal
