/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:56:47 +08:00
-/
module

public import CatLib.Classification.RankFour.RealCharacterFrame
public import CatLib.Classification.RankFour.ThirdMomentTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A small nonunit in the self-dual pivotal census

The second and third indicator estimates imply that the smallest
nonunit has Frobenius–Perron dimension less than 13. We also control
the integral squared norm of its fusion matrix. These estimates avoid
the large coefficient box in a direct use of the dimension cutoff.
-/

@[expose] public section
namespace CatLib.RankFour.Parameters
set_option maxHeartbeats 650000

private theorem degree_concentration {D r x y z q s t : ℝ}
    (large : 178 ≤ D) (total : D = 1 + x^2 + y^2 + z^2)
    (rec : D*r = 1) (mass : r+q+s+t = 1)
    (moment : 9*D*(r^2+q^2+s^2+t^2) ≤ 3*D+6+2*(x+y+z)) : 1/9 < q := by
  have dp : 0 < D := by linarith only [large]
  have rp : 0 < r := pos_of_mul_pos_right (rec ▸ one_pos) dp.le
  have small : r ≤ 1/178 := by nlinarith only [rec,mul_le_mul_of_nonneg_right large rp.le]
  have bound : 2*(x+y+z) ≤ D/8+24 := by
    linarith only [total,sq_nonneg (x-8),sq_nonneg (y-8),sq_nonneg (z-8)]
  by_contra! h
  have w : (1:ℝ)/5 ≤ (1-r)/3-q := by linarith only [h,small]
  have V : (1:ℝ)/25 ≤ (q-(1-r)/3)^2 :=
    by nlinarith only [pow_le_pow_left₀ (by norm_num) w 2]
  have lower : 1/25 + (1-2*r)/3 ≤ r^2+q^2+s^2+t^2 := by
    have u := congrArg (fun a => (1-r)*a) mass
    linarith only [u,V,sq_nonneg r,sq_nonneg (s-(1-r)/3),sq_nonneg (t-(1-r)/3)]
  linarith only [moment,bound,large,rec,mul_le_mul_of_nonneg_left lower dp.le]

private theorem min_dimension {D x y z a b c : ℝ}
    (total : D = 1+x^2+y^2+z^2) (cut : D < 3600)
    (xy : x ≤ y) (xz : x ≤ z) (min : 13 ≤ x)
    (A : D-25-4*(x+y+z) ≤ x*a + y*b + z*c)
    (aa : a ≤ x^3/D+3*(1-x^2/D)) (ab : b ≤ y^3/D+3*(1-y^2/D))
    (ac : c ≤ z^3/D+3*(1-z^2/D)) : False := by
  have ym := min.trans xy
  have zm := min.trans xz
  have xp : 0 ≤ x := by linarith only [min]
  have yp := xp.trans xy
  have zp := xp.trans xz
  have X : 0 ≤ x^2-169 := by nlinarith only [min]
  have Y : 0 ≤ y^2-169 := by nlinarith only [ym]
  have Z : 0 ≤ z^2-169 := by nlinarith only [zm]
  have large : 508 ≤ D := by linarith only [total,X,Y,Z]
  have dp : 0 < D := by linarith only [large]
  have sum : 4*(x+y+z) ≤ D/15+180 := by
    linarith only [total,sq_nonneg (x-30),sq_nonneg (y-30),sq_nonneg (z-30)]
  have fourth : x^4+y^4+z^4 ≤ (D-339)^2+2*169^2 := by
    rw [total]
    linarith only [mul_nonneg X Y, mul_nonneg X Z,mul_nonneg Y Z]
  have term {a u : ℝ} (um : 13 ≤ u) (up : 0 ≤ u) (w : u^2 ≤ D)
      (h : a ≤ u^3/D+3*(1-u^2/D)) :
      13*D*(u*a) ≤ 10*u^4+3*D*u^2 := by
    have g := (mul_le_mul_iff_of_pos_right dp).mpr h
    field_simp at g
    linarith only [mul_le_mul_of_nonneg_left g up, mul_nonneg
      (mul_nonneg (sub_nonneg.mpr um) up) (sub_nonneg.mpr w)]
  have h₁ := term min xp (by linarith only [total,Y,Z]) aa
  have h₂ := term ym yp (by linarith only [total,X,Z]) ab
  have h₃ := term zm zp (by linarith only [total,X,Y]) ac
  linarith only [h₁,h₂,h₃,fourth,mul_le_mul_of_nonneg_left sum dp.le,
    mul_le_mul_of_nonneg_left A dp.le,congrArg (D * ·) total,large,
    mul_nonneg (sub_nonneg.mpr large) (sub_nonneg.mpr cut.le),cut]

namespace RealCharacterFrame
variable {P : Parameters} {d : Fin 4 → ℝ} (R : P.RealCharacterFrame d)

private theorem remaining_degrees (large : 178 ≤ R.degree 0)
    (total : R.degree 0 = 1+(d 1)^2+(d 2)^2+(d 3)^2)
    (moment : 9*R.degree 0*(∑ a, ((R.degree a)⁻¹)^2) ≤
      3*R.degree 0+6+2*(d 1+d 2+d 3)) :
    ∀ a ≠ 0, R.degree a < 3^2 := by
  have hrec := mul_inv_cancel₀ (R.degree_pos 0).ne'
  have mass := R.column_pair 0 0
  have unit (a) : R.row a 0 = 1 := (R.character a).1
  simp only [unit,one_mul,one_div,ite_true,Fin.sum_univ_four] at mass
  rw [Fin.sum_univ_four] at moment
  intro a ha
  have h : 1/9 < (R.degree a)⁻¹ := by
    fin_cases a
    · exact (ha rfl).elim
    · exact degree_concentration large total hrec mass moment
    · exact degree_concentration (q := (R.degree 2)⁻¹) (s := (R.degree 1)⁻¹) (t := (R.degree 3)⁻¹)
        large total hrec (by linarith only [mass]) (by linarith only [moment])
    · exact degree_concentration (q := (R.degree 3)⁻¹) (s := (R.degree 1)⁻¹) (t := (R.degree 2)⁻¹)
        large total hrec (by linarith only [mass]) (by linarith only [moment])
  rw [← one_div] at h
  nlinarith only [(div_lt_div_iff₀ (by norm_num) (R.degree_pos a)).mp h]

private theorem diagonal_budget (assoc : Associative P.tensor)
    (small : d 1 < 13) (pos : 0 ≤ d 1)
    (rest : ∀ a ≠ 0, R.degree a < 3^2) : P.casimir 1 1 ≤ 177 := by
  have term (a) (ha : a ≠ 0) :
      R.row a 1^2 ≤ 9*(R.row a 1 * R.row a 1 / R.degree a) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (R.degree_pos a)).mpr
    linarith only [mul_le_mul_of_nonneg_left (rest a ha).le (sq_nonneg (R.row a 1))]
  have bound := Finset.sum_le_sum (s := Finset.univ.erase 0)
    (fun i hi => term i (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_sum] at bound
  have col := R.column_pair 1 1
  have gram := R.casimir_diagonal assoc 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0),R.first] at gram col
  simp only [ite_true] at col
  have e : (P.casimir 1 1 : ℝ) < 178 := by
    nlinarith only [bound,col,gram,pow_lt_pow_left₀ small pos (by decide : 2 ≠ 0),
      div_nonneg (mul_self_nonneg (d 1)) (R.degree_pos 0).le]
  have : P.casimir 1 1 < 178 := by exact_mod_cast e
  omega

private theorem trace_shift {L D H T : ℝ} (low : 685 ≤ L) (high : L ≤ D)
    (gap : 2*D-40 ≤ H) (sq : H^2 ≤ T*D) : (2*L-40)^2 ≤ T*L := by
  have p : 0 ≤ L := by linarith only [low]
  have dp : 0 < D := by linarith only [low, high]
  have cmp := pow_le_pow_left₀ (by linarith only [low, high]) gap 2
  have pos : 0 ≤ D*L-400 := by
    linarith only [mul_le_mul (low.trans high) low (by norm_num : (0:ℝ) ≤ 685) dp.le]
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_nonneg (sub_nonneg.mpr high) pos,
    mul_le_mul_of_nonneg_left (cmp.trans sq) p]

theorem trace_eq_degrees (assoc : Associative P.tensor) :
    (P.squaredNorm : ℝ) = ∑ i, R.degree i := by
  rw [← P.trace_casimir, Matrix.trace, Int.cast_sum]
  simp only [Matrix.diag_apply, R.casimir_diagonal assoc, degree]
  exact Finset.sum_comm

private theorem trace_test (assoc : Associative P.tensor)
    (cut : R.degree 0 < 3600) (rest : ∀ a ≠ 0, R.degree a < 3^2)
    (h : 2 * R.degree 0 - 40 ≤
      8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ))) : P.traceTest = true := by
  let L := P.normByEntries - 27
  have high : (L:ℝ) ≤ R.degree 0 := by
    dsimp [L]
    rw [Int.cast_sub, P.normByEntries_eq, R.trace_eq_degrees assoc,Fin.sum_univ_four]
    norm_num
    linarith only [rest 1 (by decide), rest 2 (by decide), rest 3 (by decide)]
  apply decide_eq_true
  change L < 685 ∨ (L < 3600 ∧ (2*L-40)^2 ≤ P.thirdWeightNorm*L)
  rcases lt_or_ge L 685 with a|a
  · exact Or.inl a
  right
  refine ⟨by exact_mod_cast high.trans_lt cut, ?_⟩
  let c (i : Fin 4) := 8 + 2*(P.tensor i i i : ℝ)
  have f : 2 * R.degree 0 - 40 ≤ ∑ i, c i * d i := by
    refine h.trans_eq ?_
    simp only [c,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have u : ∑ i, c i ^ 2 = (P.thirdWeightNorm : ℝ) := by
    norm_num [Fin.sum_univ_four,c,thirdWeightNorm,tensor,selfDualTable,Matrix.cons_val]
  have v : ∑ i, d i ^ 2 = R.degree 0 := by simp [degree,R.first]
  have j := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c d
  rw [u,v] at j
  exact_mod_cast trace_shift (by exact_mod_cast a) high f j


/-- Bound the first fusion matrix in the numbering with a smallest
nonunit first. No order of the last two labels is required. -/
theorem small_generator (assoc : Associative P.tensor)
    (dc : ∀ i, 1 ≤ d i) (xy : d 1 ≤ d 2) (xz : d 1 ≤ d 3)
    (cut : R.degree 0 < 3600) (diag : (P.casimir 1 1 : ℝ) ≤ R.degree 0)
    (tr : (P.squaredNorm:ℝ) ≤ 4*R.degree 0)
    (short₂ : 9*R.degree 0*(∑ a,((R.degree a)⁻¹)^2) ≤ 3*R.degree 0+4+2*(∑ i,d i))
    (short₃ : 36*R.degree 0*(∑ a,((R.degree a)⁻¹)^2) ≤
       10*R.degree 0+16+8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ))) :
    d 1 < 13 ∧ P.casimir 1 1 ≤ 177 ∧ P.traceTest = true := by
  have unit : d 0 = 1 := R.first ▸ (R.character 0).1
  have total : R.degree 0 = 1+(d 1)^2+(d 2)^2+(d 3)^2 := by
    rw [degree,Fin.sum_univ_four,R.first,unit,one_pow]
  have dp := R.degree_pos 0
  have xp := zero_le_one.trans (dc 1)
  rcases lt_or_ge (R.degree 0) 178 with h|h
  · have g : P.casimir 1 1 < (178:ℤ) := by exact_mod_cast diag.trans_lt h
    refine ⟨by nlinarith only [h,total,pow_le_pow_left₀ xp xy 2,
      pow_le_pow_left₀ xp xz 2], by omega, ?_⟩
    apply decide_eq_true
    left
    rw [P.normByEntries_eq]
    have : P.squaredNorm < (712:ℤ) := by
      exact_mod_cast (show (P.squaredNorm:ℝ) < 712 by linarith only [tr,h])
    omega
  simp only [Fin.sum_univ_four,unit] at short₂ short₃
  have rest := R.remaining_degrees h total (by rw [Fin.sum_univ_four];linarith only [short₂])
  have bnd : 2 * R.degree 0 - 40 ≤ 8*(∑ i,d i)+2*(∑ i,d i*(P.tensor i i i : ℝ)) := by
    simp only [Fin.sum_univ_four,unit]
    have m := R.column_pair 0 0
    have un (a) : R.row a 0 = 1 := (R.character a).1
    simp only [un,one_mul,one_div,ite_true,Fin.sum_univ_four] at m
    let r := (R.degree 0)⁻¹
    have q : 1-2*r ≤ 3*(r^2+((R.degree 1)⁻¹)^2+((R.degree 2)⁻¹)^2+((R.degree 3)⁻¹)^2) := by
      dsimp only [r]
      linarith only [m,sq_nonneg (R.degree 0)⁻¹,sq_nonneg ((R.degree 1)⁻¹-1/3),
        sq_nonneg ((R.degree 2)⁻¹-1/3),sq_nonneg ((R.degree 3)⁻¹-1/3)]
    dsimp only [r] at q
    linarith only [short₃,mul_le_mul_of_nonneg_left q dp.le,mul_inv_cancel₀ dp.ne']
  have test := R.trace_test assoc cut rest bnd
  simp only [Fin.sum_univ_four,unit] at bnd
  have low : d 1 < 13 := by
    by_contra! bad
    apply min_dimension total cut xy xz bad _ (R.diagonal_upper_of_bound 1 (by norm_num) rest)
      (R.diagonal_upper_of_bound 2 (by norm_num) rest) (R.diagonal_upper_of_bound 3 (by norm_num) rest)
    have z : P.tensor 0 0 0 = 1 := rfl
    rw [z,Int.cast_one] at bnd
    linarith only [bnd]
  exact ⟨low, R.diagonal_budget assoc low xp rest, test⟩

end RealCharacterFrame
end CatLib.RankFour.Parameters
