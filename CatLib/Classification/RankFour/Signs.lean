/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Classification.RankFour.Associativity
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Absolute rigidity of rank-four self-dual signed tables

In hexagon:2611.00645v1, three basis signs make the repeated-index coefficients
nonnegative. If the sign of `e = N₁₂₃` still differs, associativity forces
an entire group of repeated-index coefficients to vanish. Flipping that
group's sign gives `Parameters.absolute_rigidity`. Equality of the Casimir
traces under absolute domination then gives `Parameters.trace_rigidity`.
-/

@[expose] public section

namespace CatLib.RankFour

private theorem adjacent_squares {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y)
    (hs : y^2 = 1+x^2) : x = 0 := by
  have hxy : x < y := by
    by_contra! h
    nlinarith [(sq_le_sq₀ hy.le hx).2 h]
  have hsq : (x+1)^2 ≤ y^2 := (sq_le_sq₀ (by omega) hy.le).2 (by omega)
  nlinarith

private theorem vanishing_group_of_le {a b c d e f g h i j : ℤ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e) (hf : 0 ≤ f) (hi : 0 ≤ i)
    (hfd : f ≤ d) (ha : a = d+f) (hg : g = b+i) (hj : j = c+h)
    (hdh : d*h = c*d+f*h) (hfi : b*f+d*i = f*i) (hs : e^2 = 1+d*f+b*i+c*h) :
    (a = 0 ∧ d = 0 ∧ f = 0) ∨ (b = 0 ∧ g = 0 ∧ i = 0) ∨ (c = 0 ∧ h = 0 ∧ j = 0) := by
  rcases lt_or_eq_of_le hfd with hlt | rfl
  · have h0 : i = 0 := by
      by_contra hne
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < i by omega), mul_nonneg hb hf]
    rw [h0] at hfi hg hs
    rcases eq_or_lt_of_le hf with h | hp
    · subst f
      have hch : h = c := by
        have z : d * (h-c) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by omega))
      rw [hch] at hs hj
      have := adjacent_squares hc he (show e^2 = 1+c^2 by linarith)
      exact Or.inr (Or.inr (by omega))
    · have hb0 : b = 0 := (mul_eq_zero.mp (show b*f = 0 by simpa using hfi)).resolve_right hp.ne'
      exact Or.inr (Or.inl (by omega))
  · by_cases hf0 : f = 0
    · exact Or.inl (by omega)
    · have hcd : c*f = 0 := by linarith
      have hbf : b*f = 0 := by linarith
      have hc0 := (mul_eq_zero.mp hcd).resolve_right hf0
      have hb0 := (mul_eq_zero.mp hbf).resolve_right hf0
      rw [hc0, hb0] at hs
      have := adjacent_squares hf he (show e^2 = 1+f^2 by linarith)
      contradiction

/-- If `e` can be replaced by `-e` without affecting associativity, then one entire
group of repeated-index coefficients vanishes. Changing the corresponding basis
sign reverses `e` while preserving the other nine coefficients. -/
theorem vanishing_group_of_sign_ambiguity {a b c d e f g h i j : ℤ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 < e) (hf : 0 ≤ f)
    (hh : 0 ≤ h) (hi : 0 ≤ i)
    (ordinary : SelfDualEquations a b c d e f g h i j)
    (signed : SelfDualEquations a b c d (-e) f g h i j) :
    (a = 0 ∧ d = 0 ∧ f = 0) ∨ (b = 0 ∧ g = 0 ∧ i = 0) ∨ (c = 0 ∧ h = 0 ∧ j = 0) := by
  obtain ⟨o₁,o₂,o₃,_,o₅,_⟩ := ordinary
  obtain ⟨_,s₂,s₃,_,s₅,_⟩ := signed
  have cancel (x : ℤ) (hx : e*x = 0) : x = 0 := (mul_eq_zero.mp hx).resolve_left he.ne'
  have ha : a = d+f := sub_eq_zero.mp (cancel _ (by linarith))
  have hg : g = b+i := sub_eq_zero.mp (cancel _ (by linarith))
  have hj : j = c+h := sub_eq_zero.mp (cancel _ (by linarith))
  have hdh : d*h = c*d+f*h := by linarith
  have hfi : b*f+d*i = f*i := by linarith
  have hs : e^2 = 1+d*f+b*i+c*h := by rw [ha, hg] at o₁; linarith
  rcases le_total f d with hfd | hdf
  · exact vanishing_group_of_le hb hc hd he hf hi hfd ha hg hj hdh hfi hs
  · have swapped := vanishing_group_of_le (a:=a) (g:=j) (j:=g) hc hb hf he hd hh hdf
      (by omega) hj hg (by linarith : f*i = b*f+d*i) (by linarith : c*d+f*h=d*h)
      (by linarith : e^2 = 1+f*d+c*h+b*i)
    rcases swapped with h | h | h <;> omega

/-- Integral parameters of a self-dual ordinary or signed table, in the paper's order. -/
@[ext] structure Parameters where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ
  i : ℤ
  j : ℤ

namespace Parameters

def tensor (p : Parameters) := selfDualTable p.a p.b p.c p.d p.e p.f p.g p.h p.i p.j

def equations (p : Parameters) := SelfDualEquations p.a p.b p.c p.d p.e p.f p.g p.h p.i p.j

def absolute (p : Parameters) : Parameters :=
  ⟨|p.a|, |p.b|, |p.c|, |p.d|, |p.e|, |p.f|, |p.g|, |p.h|, |p.i|, |p.j|⟩

/-- Independent sign changes of `X,Y,Z`, leaving the tensor unit fixed. -/
def gauge (p : Parameters) (x y z : ℤ) : Parameters :=
  ⟨x*p.a,y*p.b,z*p.c,x*p.d,x*y*z*p.e,x*p.f,y*p.g,z*p.h,y*p.i,z*p.j⟩

abbrev IsSign (x : ℤ) := x = 1 ∨ x = -1

theorem gauge_equations {p : Parameters} (hp : p.equations) {x y z : ℤ}
    (hx : IsSign x) (hy : IsSign y) (hz : IsSign z) : (p.gauge x y z).equations := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hp
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [equations, gauge, SelfDualEquations] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem three_products {a b c d e f : ℤ}
    (h : a*b+c*d+e*f = |a| * |b| + |c| * |d| + |e| * |f|) : 0 ≤ a*b ∧ 0 ≤ c*d ∧ 0 ≤ e*f := by
  simp only [← abs_mul] at h
  have A := le_abs_self (a*b)
  have B := le_abs_self (c*d)
  have C := le_abs_self (e*f)
  have := abs_nonneg (a*b)
  have := abs_nonneg (c*d)
  have := abs_nonneg (e*f)
  omega

private theorem align {a b c : ℤ} (hab : 0 ≤ a*b) (hac : 0 ≤ a*c) (hbc : 0 ≤ b*c) :
    ∃ s : ℤ, IsSign s ∧ s*a = |a| ∧ s*b = |b| ∧ s*c = |c| := by
  by_cases hn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  · obtain ⟨ha,hb,hc⟩ := hn
    exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg ha], by simp [abs_of_nonneg hb],
      by simp [abs_of_nonneg hc]⟩
  · have same {x y : ℤ} (h : 0 ≤ x*y) : (x < 0 → y ≤ 0) ∧ (y < 0 → x ≤ 0) := by
      constructor
      · intro hx
        by_contra! hy
        exact (mul_neg_of_neg_of_pos hx hy).not_ge h
      · intro hy
        by_contra! hx
        exact (mul_neg_of_pos_of_neg hx hy).not_ge h
    have A := same hab
    have B := same hac
    have C := same hbc
    refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩ <;> rw [neg_one_mul, abs_of_nonpos (by omega)]

/-- Absolute rigidity of rank-four self-dual signed tables. If taking absolute
values preserves associativity, then independent signs on the three nonunit
basis vectors realize the passage to absolute values. -/
theorem absolute_rigidity (p : Parameters) (signed : Associative p.tensor)
    (ordinary : Associative p.absolute.tensor) :
    ∃ x y z : ℤ, (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) ∧ (z = 1 ∨ z = -1) ∧
      p.gauge x y z = p.absolute := by
  have hs : p.equations := (selfDual_associative_iff ..).mp signed
  have hn : p.absolute.equations := (selfDual_associative_iff ..).mp ordinary
  obtain ⟨s₁,_,_,s₄,_,s₆⟩ := (show p.equations from hs)
  obtain ⟨n₁,_,_,n₄,_,n₆⟩ := (show p.absolute.equations from hn)
  simp only [absolute, sq_abs] at n₁ n₄ n₆
  obtain ⟨ad,bg,ch⟩ := three_products (a:=p.a) (b:=p.d) (c:=p.b) (d:=p.g) (e:=p.c) (f:=p.h)
    (by linarith only [s₁,n₁])
  obtain ⟨af,bi,cj⟩ := three_products (a:=p.a) (b:=p.f) (c:=p.b) (d:=p.i) (e:=p.c) (f:=p.j)
    (by linarith only [s₄,n₄])
  obtain ⟨df,gi,hj⟩ := three_products (a:=p.d) (b:=p.f) (c:=p.g) (d:=p.i) (e:=p.h) (f:=p.j)
    (by linarith only [s₆,n₆])
  obtain ⟨x,hx,xa,xd,xf⟩ := align ad af df
  obtain ⟨y,hy,yb,yg,yi⟩ := align bg bi gi
  obtain ⟨z,hz,zc,zh,zj⟩ := align ch cj hj
  have heabs : |x*y*z*p.e| = |p.e| := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
  by_cases same : x*y*z*p.e = |p.e|
  · refine ⟨x,y,z,hx,hy,hz,?_⟩
    ext <;> simp [gauge, absolute, xa,xd,xf,yb,yg,yi,zc,zh,zj,same]
  have negated : x*y*z*p.e = -|p.e| := by
    rcases le_or_gt 0 (x*y*z*p.e) with hp | hp
    · rw [abs_of_nonneg hp] at heabs
      contradiction
    · rw [abs_of_neg hp] at heabs
      omega
  have hepos : 0 < |p.e| := by have := abs_nonneg p.e; omega
  have hflip := gauge_equations hs hx hy hz
  simp only [equations,gauge,xa,xd,xf,yb,yg,yi,zc,zh,zj,negated] at hflip
  have zeroGroup := vanishing_group_of_sign_ambiguity (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) hepos (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hn hflip
  simp only [absolute] at zeroGroup
  have flip {s : ℤ} (h : IsSign s) : IsSign (-s) := by rcases h with rfl | rfl <;> decide
  rcases zeroGroup with zero | zero | zero
  · obtain ⟨za,zd,zf⟩ := zero
    refine ⟨-x,y,z,flip hx,hy,hz,?_⟩
    ext <;> simp [absolute,gauge,neg_mul,xa,xd,xf,yb,yg,yi,zc,zh,zj,za,zd,zf,negated]
  · obtain ⟨zb,zg,zi⟩ := zero
    refine ⟨x,-y,z,hx,flip hy,hz,?_⟩
    ext <;> simp [absolute,gauge,neg_mul,mul_neg,xa,xd,xf,yb,yg,yi,zc,zh,zj,zb,zg,zi,negated]
  · obtain ⟨zc',zh',zj'⟩ := zero
    refine ⟨x,y,-z,hx,hy,flip hz,?_⟩
    ext <;> simp [absolute,gauge,neg_mul,mul_neg,xa,xd,xf,yb,yg,yi,zc,zh,zj,zc',zh',zj',negated]

theorem gauge_tensor (p : Parameters) {x y z : ℤ}
    (hx : IsSign x) (hy : IsSign y) (hz : IsSign z) (i j k : Fin 4) :
    let s := ![1,x,y,z]
    (p.gauge x y z).tensor i j k = s i * s j * s k * p.tensor i j k := by
  have sign_sq {w : ℤ} (h : IsSign w) : w^2 = 1 := by rcases h with rfl | rfl <;> decide
  have sign_cube {w : ℤ} (h : IsSign w) : w^3 = w := by rcases h with rfl | rfl <;> decide
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [gauge,tensor,selfDualTable,Matrix.cons_val] <;> ring_nf <;>
    simp [sign_sq hx,sign_sq hy,sign_sq hz,sign_cube hx,sign_cube hy,sign_cube hz]

/-- In a self-dual orthonormal basis this squared tensor norm is the trace of
the Casimir operator `∑ᵢ Lᵢ Lᵢᵀ`. -/
def squaredNorm (p : Parameters) : ℤ := ∑ i, ∑ j, ∑ k, (p.tensor i j k)^2

/-- The Casimir matrix in row convention, also for a signed tensor. -/
def casimir (p : Parameters) : Matrix (Fin 4) (Fin 4) ℤ :=
  ∑ i, Matrix.of (p.tensor i) * (Matrix.of (p.tensor i)).transpose

/-- A change of signs conjugates the Casimir matrix by the same diagonal
involution. In particular it leaves the characteristic polynomial unchanged. -/
theorem gauge_casimir (p : Parameters) {x y z : ℤ}
    (hx : IsSign x) (hy : IsSign y) (hz : IsSign z) :
    let s : Fin 4 → ℤ := ![1,x,y,z]
    (p.gauge x y z).casimir = Matrix.diagonal s * p.casimir * Matrix.diagonal s := by
  let s : Fin 4 → ℤ := ![1,x,y,z]
  have hs (i : Fin 4) : s i * s i = 1 := by
    fin_cases i <;> simp [s,Matrix.cons_val] <;>
      first | rcases hx with rfl | rfl <;> decide | rcases hy with rfl | rfl <;> decide |
        rcases hz with rfl | rfl <;> decide
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [casimir, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [gauge_tensor p hx hy hz]
  change (s k * s i * s l * _) * (s k * s j * s l * _) = _
  linear_combination (s i * s j * s l^2 * p.tensor k i l * p.tensor k j l) * hs k +
    (s i * s j * p.tensor k i l * p.tensor k j l) * hs l

theorem trace_casimir (p : Parameters) : p.casimir.trace = p.squaredNorm := by
  rw [casimir, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, squaredNorm, sq]

/-- Trace saturation. Entrywise absolute domination, equality of the two
squared tensor norms, and associativity give one sign change of the basis
that identifies the two full multiplication tensors. -/
theorem trace_rigidity (p n : Parameters) (hp : Associative p.tensor) (hn : Associative n.tensor)
    (dom : ∀ i j k, |p.tensor i j k| ≤ n.tensor i j k) (htrace : p.casimir.trace = n.casimir.trace) :
    ∃ s : Fin 4 → ℤ, s 0 = 1 ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i j k, n.tensor i j k = s i * s j * s k * p.tensor i j k := by
  simp only [trace_casimir] at htrace
  have le (i j k) : (p.tensor i j k)^2 ≤ (n.tensor i j k)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dom i j k) 2
  have heq (i j k) : |p.tensor i j k| = n.tensor i j k := by
    have h₁ := (Finset.sum_eq_sum_iff_of_le fun i _ =>
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => le i j k).mp htrace i (Finset.mem_univ _)
    have h₂ := (Finset.sum_eq_sum_iff_of_le fun j _ => Finset.sum_le_sum fun k _ => le i j k).mp
      h₁ j (Finset.mem_univ _)
    have h₃ := (Finset.sum_eq_sum_iff_of_le fun k _ => le i j k).mp h₂ k (Finset.mem_univ _)
    exact (sq_eq_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (dom i j k))).1
      (by simpa only [sq_abs] using h₃)
  have hpn : p.absolute = n := by
    ext
    · exact heq 1 1 1
    · exact heq 1 1 2
    · exact heq 1 1 3
    · exact heq 1 2 2
    · exact heq 1 2 3
    · exact heq 1 3 3
    · exact heq 2 2 2
    · exact heq 2 2 3
    · exact heq 2 3 3
    · exact heq 3 3 3
  obtain ⟨x,y,z,hx,hy,hz,hg⟩ := absolute_rigidity p hp (hpn ▸ hn)
  refine ⟨![1,x,y,z],rfl,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact hx | exact hy | exact hz | exact Or.inl rfl
  · intro i j k
    rw [← hpn, ← hg]
    exact gauge_tensor p hx hy hz i j k

end Parameters

end CatLib.RankFour
