/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:52:52 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Finiteness

/-! # Conditional averages over the stabilizer of a root of unity -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
namespace Sample
variable (A : Sample N)

/-- Counting the conjugates with multiplicity in a Galois sample. -/
theorem sum_orbit (hx : x ∈ R N) (f : ℂ → ℝ) :
    (orbit x).card * (∑ i, f (A.g i x)) = A.size * ∑ y ∈ orbit x, f y := by
  have ix := integral A.pos hx
  have h (y : ℂ) (hy : y ∈ orbit x) : (∑ i, f (A.g i x)) = ∑ i, f (A.g i y) := by
    obtain ⟨σ,rfl⟩ := (mem_orbit ix).mp hy
    obtain ⟨π,a⟩ := A.perm σ
    simp_rw [← fun i => a i x hx]
    exact (Equiv.sum_comp π (fun i => f (A.g i x))).symm
  rw [← nsmul_eq_mul,← sum_const,sum_congr rfl h,sum_comm]
  simp_rw [orbit_sum ix _ f]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def fixing (z : ℂ) : Finset (Fin A.size) := univ.filter fun i => A.g i z = z

theorem count_fixing (hz : z ∈ R N) :
    (orbit z).card * (A.fixing z).card = A.size := by
  have mem : z ∈ orbit z := (mem_orbit (integral A.pos hz)).mpr ⟨AlgEquiv.refl,rfl⟩
  have h := A.sum_orbit hz (fun y => if y = z then 1 else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have e : (orbit z).filter (· = z) = {z} := by ext; simp; aesop
  rw [e,card_singleton,Nat.cast_one,mul_one] at h
  unfold fixing
  exact_mod_cast h

theorem fixing_pos (hz : z ∈ R N) : 0 < (A.fixing z).card :=
  Nat.pos_of_mul_pos_left ((A.count_fixing hz).symm ▸ A.nonempty :
    0 < (orbit z).card * (A.fixing z).card)

theorem count_le (hz : z ∈ R N) (hz' : z ^ M = 1) (hm : 0 < M) :
    A.size ≤ M * (A.fixing z).card := by
  refine (A.count_fixing hz).symm.le.trans ?_
  apply Nat.mul_le_mul_right
  have sub : orbit z ⊆ (Polynomial.nthRootsFinset M (1 : ℂ)) := by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem_orbit (integral A.pos hz)).mp hy
    rw [Polynomial.mem_nthRootsFinset hm,← map_pow,hz',map_one]
  let := NeZero.of_pos hm
  exact (card_le_card sub).trans_eq (Complex.isPrimitiveRoot_exp M hm.ne').card_nthRootsFinset

/-- Conditional average on automorphisms fixing z. -/
def conditional (z x : ℂ) : ℂ := (∑ i ∈ A.fixing z, A.g i x) / (A.fixing z).card

theorem invariant_of_fixing (hz : z ∈ R N) (hx : x ∈ R N) {σ : Aut} (fix : σ z = z) :
    A.conditional z (σ x) = A.conditional z x := by
  obtain ⟨π,h⟩ := A.perm σ
  unfold conditional fixing
  rw [sum_filter,sum_filter,← Equiv.sum_comp π
    (fun i => if A.g i z = z then A.g i x else 0)]
  simp only [fun i => h i z hz,fun i => h i x hx,fix]

theorem conditional_le_one (hz : z ∈ R N) (root : IsOfFinOrder x) :
    ‖A.conditional z x‖ ≤ 1 := by
  obtain ⟨k,hk,e⟩ := isOfFinOrder_iff_pow_eq_one.mp root
  have unit (i) : ‖A.g i x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow,e,map_one] : A.g i x ^ k = 1) hk.ne'
  rw [conditional,norm_div,Complex.norm_natCast,div_le_one (Nat.cast_pos.mpr (A.fixing_pos hz))]
  exact (norm_sum_le _ _).trans_eq (by simp [unit])

end Sample
end CatLib.CyclotomicMean
