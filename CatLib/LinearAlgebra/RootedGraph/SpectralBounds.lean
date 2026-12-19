/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:07:21 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.LowerBound
public import CatLib.LinearAlgebra.RootedGraph.Abelian

/-! # Degree, house and gap bounds from a rooted graph -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
open SpectralOutliers

theorem perron_integral : IsIntegral ℤ (G.perron.r : ℂ) := by
  obtain ⟨p,hp,roots⟩ := G.polynomial
  exact ⟨p,hp,(roots _).mp G.perron_mem⟩

theorem perron_degree : (orbit (G.perron.r : ℂ)).card ≤ Fintype.card G.V := by
  choose n hn using G.nat
  let A : Matrix G.V G.V ℤ := Matrix.of fun i j => n i j
  have e : G.adj.map Complex.ofReal = A.map (Int.castRingHom ℂ) := by
    ext i j
    simp [A,hn]
  have mem := G.perron_mem
  rw [e,PositiveBasis.spectrum_integer_matrix] at mem
  rw [orbit_degree G.perron_integral]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min ℤ _ A.charpoly_monic mem)).trans
    A.charpoly_natDegree_eq_dim.le

theorem tail_size (n : ℕ) : Fintype.card (G.tail n).V = Fintype.card G.V + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tail_succ]
    change Fintype.card (Option (G.tail n).V) = _
    rw [Fintype.card_option,ih,Nat.add_assoc]

theorem row_le_size (i : G.V) : ∑ j, G.adj i j ≤ G.sizeAt i :=
  le_add_of_nonneg_right (by split <;> norm_num)

theorem tail_rows {B : ℝ} (two : 2 ≤ B) (rows : ∀ i, G.sizeAt i ≤ B) (n : ℕ) :
    ∀ i, ∑ j, (G.tail n).adj i j ≤ B := by
  have h : ∀ i, (G.tail n).sizeAt i ≤ B := by
    induction n with
    | zero => exact rows
    | succ n ih =>
      rw [tail_succ]
      rintro (_|i)
      · exact (G.tail n).sizeAt_grow.1.le.trans two
      exact ((G.tail n).sizeAt_grow.2 i).le.trans (ih i)
  exact fun i => ((G.tail n).row_le_size i).trans (h i)

theorem perron_house {B : ℝ} (rows : ∀ i, ∑ j, G.adj i j ≤ B) (σ : Aut) :
    ‖σ (G.perron.r : ℂ)‖ ≤ B := by
  obtain ⟨a,w,nw,eq,e⟩ := conjugate G.nat G.symm G.perron_ne G.perron.eigen σ
  rw [← e,Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by by_contra! h; exact nw (funext h)
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun j => |w j|) ⟨i,mem_univ _⟩
  apply le_of_mul_le_mul_right _ ((abs_pos.mpr hi).trans_le (top i (mem_univ i)))
  rw [← abs_mul,← show (G.adj *ᵥ w) j = a * w j from congrFun eq j]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (rows j) (abs_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun l _ => by
    rw [abs_mul,abs_of_nonneg (G.nn _ _)]
    exact mul_le_mul_of_nonneg_left (top l (mem_univ _)) (G.nn _ _)

theorem few_outliers (n : ℕ) :
    (outliers 4 (G.tail n).index).card ≤ 2 * Fintype.card G.V := by
  obtain ⟨_,h⟩ := G.uniform
  obtain ⟨s,k,_,low⟩ := h n
  let T := G.tail n
  have le := outliers_le T.nat T.symm T.perron_ne T.perron.eigen s (b := 2)
    (by norm_num) (fun i hi => (T.row_le_size i).trans (low i hi)) T.integral
  rw [show (2:ℝ)^2 = 4 by norm_num] at le
  exact le.trans (Nat.mul_le_mul_left _ k)

def gapDenom (s B : ℕ) := (B+2)^(s+6)

theorem tail_gap {B : ℕ} (two : 2 ≤ (B:ℝ)) (rows : ∀ i, G.sizeAt i ≤ B)
    (ad : ¬ IsAD G) {n : ℕ} (hn : 6 ≤ n) :
    2 + 1/(gapDenom (Fintype.card G.V) B:ℝ) ≤ (G.tail n).perron.r := by
  let T := G.tail 6
  have gt : 2 < T.perron.r := G.supercritical ad
  have bound (σ : Aut) : ‖σ (T.perron.r : ℂ) - 2‖ ≤ (B:ℝ)+2 := by
    refine (norm_sub_le _ _).trans (add_le_add (T.perron_house (G.tail_rows two rows 6) σ) ?_)
    norm_num
  have nz : (T.perron.r : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast gt.ne')
  have lower := norm_lower T.perron_integral (fun x => x - 2) (by intros; simp [map_ofNat])
    (T.perron_integral.sub (by simpa using (isIntegral_intCast (B := ℂ) 2))) nz
    (by linarith : 1 ≤ (B:ℝ)+2) bound (T.perron_degree.trans (G.tail_size 6).le)
  rw [← Complex.ofReal_ofNat 2,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr gt)] at lower
  refine le_trans ?_ (G.strictMono.monotone hn)
  change 2 + _ ≤ T.perron.r
  rw [add_comm,← le_sub_iff_add_le,gapDenom]
  push_cast
  exact (div_le_iff₀ (by positivity)).mpr lower
end CatLib.RootedGraph
