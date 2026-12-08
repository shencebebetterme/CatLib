module

public import CatLib.FusionRing.RankThree.Arithmetic
public import CatLib.FusionRing.RankThree.NormalForms
public import CatLib.FusionRing.Table.DimensionCharacter
public import Mathlib.Topology.Order.IntermediateValue

/-! # Existence of the positive rank-three dimension character

For k > 0 the relation xy = kx + ly eliminates y. The resulting cubic
has a real root beyond l. Associativity supplies the last dimension equation.
-/

@[expose] public section

namespace CatLib.RankThree.Parameters

private theorem dimensions_of_pos_k (p : Parameters) (hk : 0 < p.k) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x^2 = 1+p.m*x+p.k*y ∧
      y^2 = 1+p.l*x+p.n*y ∧ x*y = p.k*x+p.l*y := by
  let k : ℝ := p.k
  let l : ℝ := p.l
  let m : ℝ := p.m
  let n : ℝ := p.n
  have K : 0 < k := Nat.cast_pos.mpr hk
  have L : 0 ≤ l := Nat.cast_nonneg _
  have M : 0 ≤ m := Nat.cast_nonneg _
  let f := fun x : ℝ => (x-l)*(x*(x-m)-1) - k^2*x
  let b := l+m+k^2+2
  have hb : 1 ≤ b-l := by dsimp [b]; nlinarith [sq_nonneg k]
  have hb' : 1 ≤ b := by linarith
  have high : 0 ≤ f b := by
    have u : 0 ≤ b*(b-m)-1-k^2*b := by
      have e : b-m-k^2 = l+2 := by dsimp [b]; ring
      nlinarith [mul_nonneg (by linarith only [e, L] : 0 ≤ b-m-k^2-2) (by linarith : 0 ≤ b)]
    have v : 0 ≤ b*(b-m)-1 := by nlinarith [mul_nonneg (sq_nonneg k) (by linarith : 0 ≤ b)]
    dsimp only [f]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) v]
  obtain ⟨a, ha, hab, low⟩ : ∃ a, l ≤ a ∧ a ≤ b ∧ f a < 0 := by
    by_cases hl : l = 0
    · refine ⟨1, by linarith, hb', ?_⟩
      dsimp [f]
      nlinarith [sq_pos_of_pos K]
    · refine ⟨l, le_rfl, by linarith, ?_⟩
      dsimp [f]
      nlinarith [mul_pos (sq_pos_of_pos K) (lt_of_le_of_ne L (Ne.symm hl))]
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨x, hx, root⟩ := intermediate_value_Icc hab cont.continuousOn
    (show 0 ∈ Set.Icc (f a) (f b) from ⟨low.le, high⟩)
  have hxl : l < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · exact False.elim (low.ne (h ▸ root))
    · exact ha.trans_lt h
  have hxpos := L.trans_lt hxl
  let y := k*x/(x-l)
  have hypos : 0 < y := div_pos (mul_pos K hxpos) (sub_pos.mpr hxl)
  have hy := (eq_div_iff (sub_ne_zero.mpr hxl.ne')).mp (show y = k*x/(x-l) from rfl)
  have hxy : x*y = k*x+l*y := by linarith only [hy]
  dsimp only [f] at root
  have hz : (x-l)*(x^2-(1+m*x+k*y)) = 0 := by
    linear_combination root - k*hy
  have hxx := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxl.ne'))
  have assoc : k^2+l^2 = k*n+l*m+1 := by
    dsimp [k,l,m,n]
    exact_mod_cast p.assoc
  have hz' : k*(y^2-(1+l*x+n*y)) = 0 := by
    linear_combination (k-y)*hxx + (x+l-m)*hxy + y*assoc
  exact ⟨x, y, hxpos, hypos, hxx, sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left K.ne'), hxy⟩

/-- Every rank-three self-dual presentation has a positive dimension character,
independently of whether it admits a fusion categorification. -/
theorem exists_dimensionCharacter (p : Parameters) :
    ∃ d, (selfDualTable p.k p.l p.m p.n).DimensionCharacter d := by
  obtain ⟨x, y, hx, hy, hxx, hyy, hxy⟩ :
      ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x^2 = 1+p.m*x+p.k*y ∧
        y^2 = 1+p.l*x+p.n*y ∧ x*y = p.k*x+p.l*y := by
    by_cases hk : 0 < p.k
    · exact dimensions_of_pos_k p hk
    · have hl : 0 < p.l := by
        have h := p.assoc
        by_contra! e
        simp [show p.l = 0 by omega, show p.k = 0 by omega] at h
      obtain ⟨y,x,hy,hx,hyy,hxx,hxy⟩ := dimensions_of_pos_k p.swap hl
      simp only [swap] at hxx hyy hxy
      exact ⟨x,y,hx,hy,by linarith only [hxx],by linarith only [hyy],by linarith only [hxy]⟩
  refine ⟨![1,x,y], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hx, hy]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [selfDualTable, Fin.sum_univ_three] <;>
      nlinarith only [hxx, hyy, hxy]

/-- The positive dimension character in the presentation basis. Its values
are independent of the chosen witness by `FusionTable.DimensionCharacter.unique`. -/
noncomputable def dimension (p : Parameters) : Fin 3 → ℝ :=
  Classical.choose p.exists_dimensionCharacter

theorem dimension_character (p : Parameters) :
    (selfDualTable p.k p.l p.m p.n).DimensionCharacter p.dimension :=
  Classical.choose_spec p.exists_dimensionCharacter

end CatLib.RankThree.Parameters
