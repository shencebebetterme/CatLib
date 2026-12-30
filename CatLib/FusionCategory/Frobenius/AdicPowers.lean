/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:51:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CompactMatrices
public import CatLib.FusionCategory.Frobenius.AdicFamily

/-! # Prime-to-p powers near the identity

If a p-adic matrix is sufficiently close to the identity, raising it
to an integer power prime to p preserves the largest entry norm of
its difference from the identity. We use this to control powers
converging to one at a different residue characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open IsUltrametricDist Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [hp : Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "M" => Matrix I I K

private theorem power_remainder (A : M) {D : ℝ} (hd : 0 ≤ D) (lt : D < 1)
    (b : ∀ i j, ‖(A-1) i j‖ ≤ D) (n : ℕ) (i j : I) :
    ‖(A^n-1-n • (A-1)) i j‖ ≤ D*D ∧ ‖(A^n-1) i j‖ ≤ D := by
  induction n generalizing i j with
  | zero => simp [hd,mul_nonneg hd hd]
  | succ n ih =>
    have product : ‖((A^n-1)*(A-1)) i j‖ ≤ D*D := by
      rw [Matrix.mul_apply]
      apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hd hd)
      intro k _
      rw [norm_mul]
      exact mul_le_mul (ih i k).2 (b k j) (norm_nonneg _) hd
    have eq : A^(n+1)-1-(n+1) • (A-1) =
        (A^n-1-n • (A-1)) + (A^n-1)*(A-1) := by
      rw [pow_succ,add_smul,one_smul,mul_sub,sub_mul,mul_one,one_mul]
      abel
    have main : ‖(A^(n+1)-1-(n+1) • (A-1)) i j‖ ≤ D*D := by
      rw [eq,Matrix.add_apply]
      exact (norm_add_le_max _ _).trans (max_le (ih i j).1 product)
    refine ⟨main,?_⟩
    rw [← sub_add_cancel (A^(n+1)-1) ((n+1) • (A-1)), Matrix.add_apply]
    apply (norm_add_le_max _ _).trans
    refine max_le (main.trans (mul_le_of_le_one_right hd lt.le)) ?_
    rw [Matrix.smul_apply,nsmul_eq_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _)).trans (b i j)

def nearOne (A : M) : Prop := ∀ i j, ‖(A-1) i j‖ < 1

theorem nearOne_open : IsOpen {A : M | nearOne A} := by
  unfold nearOne
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt (((continuous_id.sub continuous_const).matrix_elem i j).norm) continuous_const

private theorem max_entry {A : M} (s : nearOne A) (ne : A ≠ 1) :
    ∃ i j, 0 < ‖(A-1) i j‖ ∧ ∀ n : ℕ, ¬p ∣ n → ‖(A^n-1) i j‖ = ‖(A-1) i j‖ := by
  obtain ⟨a,b,h⟩ : ∃ a b, (A-1) a b ≠ 0 := by
    by_contra! he
    exact ne (sub_eq_zero.mp (Matrix.ext he))
  obtain ⟨⟨i,j⟩,_,hi⟩ := Finset.univ.exists_max_image
    (fun z : I × I => ‖(A-1) z.1 z.2‖) ⟨(a,b),Finset.mem_univ _⟩
  let D := ‖(A-1) i j‖
  have pos : 0 < D := (norm_pos_iff.mpr h).trans_le (hi (a,b) (Finset.mem_univ _))
  refine ⟨i,j,pos,fun n hn => ?_⟩
  have e := (power_remainder A pos.le (s i j)
    (fun k l => hi (k,l) (Finset.mem_univ _)) n i j).1
  have small := e.trans_lt (mul_lt_of_lt_one_right pos (s i j))
  have unit : ‖(n : K)‖ = 1 := by
    simpa only [map_natCast] using (norm_algebraMap' K (n : ℚ_[p])).trans
      (Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hn))
  have he : ‖(n • (A-1)) i j‖ = D := by rw [Matrix.smul_apply,nsmul_eq_mul,norm_mul,unit,one_mul]
  rw [← sub_add_cancel (A^n-1) (n • (A-1)), Matrix.add_apply,
    norm_add_eq_max_of_norm_ne_norm (small.trans_eq he.symm).ne,he,max_eq_right small.le]

theorem small_power_limit {A : M} {q : ℕ} (hq : p.Coprime q)
    (s : nearOne A) (t : Tendsto (fun n : ℕ => A^(q^n)) atTop (𝓝 1)) : A = 1 := by
  by_contra ne
  obtain ⟨i,j,h,e⟩ := max_entry s ne
  have c : Continuous fun B : M => ‖(B-1) i j‖ :=
    ((continuous_id.sub continuous_const).matrix_elem i j).norm
  have lim := (c.tendsto 1).comp t
  have eq : (fun n : ℕ => ‖(A^(q^n)-1) i j‖) = fun _ => ‖(A-1) i j‖ :=
    funext fun n => e _ (hp.out.coprime_iff_not_dvd.mp (hq.pow_right n))
  have z : ‖(A-1) i j‖ = ‖((1 : M)-1) i j‖ :=
    tendsto_nhds_unique (by rw [← eq]; exact lim) tendsto_const_nhds |>.symm
  exact h.ne' (by simpa using z)

theorem power_limit {A : M} {q m : ℕ} (hq : p.Coprime q) (hm : m.Coprime q)
    (s : nearOne (A^m)) (t : Tendsto (fun n : ℕ => A^(q^n)) atTop (𝓝 1)) : A = 1 := by
  have e : A^m = 1 := small_power_limit hq s (by
    simpa only [← pow_mul, mul_comm m,one_pow] using t.pow m)
  have ev := t.eventually (nearOne_open.mem_nhds (show nearOne (1 : M) by
    intro i j; simp))
  obtain ⟨k,hk⟩ := ev.exists
  have f : A^(q^k) = 1 := small_power_limit hq hk (by
    simpa only [← pow_mul,← pow_add,add_comm k,Function.comp_def] using
      t.comp (tendsto_add_atTop_nat k))
  exact orderOf_eq_one_iff.mp (((hm.pow_right k).coprime_dvd_left
    (orderOf_dvd_of_pow_eq_one e)).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one f))

end CatLib.Frobenius.External.Companion
