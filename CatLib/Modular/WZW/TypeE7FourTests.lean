/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:43:09 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Letter
public import CatLib.Modular.WZW.ProbeTests

/-! # Four independent tests on the E₇ minuscule steps

The coefficient function is supported on a subset of four possible
weights. A missing weight contributes zero. After forming the vector
of coefficients, the four tests give an ordinary matrix equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

def momentMatrix (r s p : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![fun _ => 1, r, s, p]

theorem moment_det (r s p : Fin 4 → ℂ) :
    (momentMatrix r s p).det =
      ((r 1-r 0)*(s 2-s 0) - (r 2-r 0)*(s 1-s 0)) * (p 3-p 0) -
      ((p 1-p 0)*(s 2-s 0) - (p 2-p 0)*(s 1-s 0)) * (r 3-r 0) -
      ((r 1-r 0)*(p 2-p 0) - (r 2-r 0)*(p 1-p 0)) * (s 3-s 0) := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,momentMatrix,
    Fin.succAbove,Fin.castSucc_lt_iff_succ_le]
  ring

variable {k : ℕ}
local notation "W" => Weight DynkinType.E₇ (k+1)

theorem four_tests (a : Weight .E₇ k) (f R : W → ℂ)
    (hs : ∀ (x : W) (i : Fin 28), x.degree = a.degree + eps i →
      R x = letter k a.val 0 / letter k a.val i)
    (ho : (1 : W → ℂ) ∈ tests f) (hR : R ∈ tests f)
    (hi : (fun x => (R x)⁻¹) ∈ tests f)
    (hp : (fun x : W => ∑ j, y k x.val j) ∈ tests f)
    (row : Fin 4 → Fin 28) (hj : Function.Injective row)
    (supp : ∀ x, f x ≠ 0 → ∃ i, x.degree = a.degree + eps (row i))
    (r s p : Fin 4 → ℂ) (A B : ℂ)
    (hr : ∀ i, letter k a.val 0 / letter k a.val (row i) = r i)
    (he : ∀ i, A * (r i)⁻¹ = s i)
    (hg : ∀ (x : W) i, x.degree = a.degree + eps (row i) → B * (∑ j, y k x.val j) = p i)
    (hd : (momentMatrix r s p).det ≠ 0) (x : W) : f x = 0 := by
  classical
  let coeff (i : Fin 4) := ∑ z : W, if z.degree = a.degree + eps (row i) then f z else 0
  have test (t : Fin 4 → ℂ) (G : W → ℂ) (h : G ∈ tests f)
      (e : ∀ (z : W) i, z.degree = a.degree + eps (row i) → G z = t i) :
      t ⬝ᵥ coeff = 0 := by
    change ∑ z, f z * G z = 0 at h
    unfold dotProduct coeff
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : f z = 0
    · simp [hz]
    obtain ⟨i,hi⟩ := supp z hz
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left hi,e z i hi,mul_comm]
    intro j _ hji
    have hn : z.degree ≠ a.degree + eps (row j) := by
      intro h'
      have ee : step (true,row j) = step (true,row i) := add_left_cancel (h'.symm.trans hi)
      exact hji (hj (congrArg Prod.snd (step_injective ee)))
    rw [ite_eq_right hn,mul_zero]
  have hm : momentMatrix r s p *ᵥ coeff = 0 := by
    ext i
    fin_cases i
    · exact test (fun _ => 1) 1 ho (by intros; rfl)
    · exact test r R hR (fun z i h => (hs z _ h).trans (hr i))
    · exact test s _ ((tests f).smul_mem A hi) (by
        intro z i h
        change A * (R z)⁻¹ = _
        rw [hs z _ h,hr,he])
    · exact test p _ ((tests f).smul_mem B hp) hg
  have hzero := Matrix.eq_zero_of_mulVec_eq_zero hd hm
  by_contra hx
  obtain ⟨i,h⟩ := supp x hx
  have hz : coeff i = 0 := congrFun hzero i
  unfold coeff at hz
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),ite_eq_left h] at hz
  · exact hx hz
  intro z _ hzx
  exact ite_eq_right (fun e => hzx (Weight.degree_injective (e.trans h.symm)))

end CatLib.WZW.TypeE7
