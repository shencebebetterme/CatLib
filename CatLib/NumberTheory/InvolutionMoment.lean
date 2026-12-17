/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:56:04 +08:00
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-! # The two additional rows in the induction of an invertible involution -/

@[expose] public section
namespace CatLib
open scoped BigOperators

/-- Squared norm two on a finite set forces exactly two entries, both one. -/
theorem two_rows_of_sum_square_two {J : Type*} [DecidableEq J] (S : Finset J) (n : J → ℕ)
    (eqn : ∑ j∈S, (n j)^2 = 2) :
    ∃ j∈S, ∃ k∈S, j≠k ∧ n j=1 ∧ n k=1 ∧ ∀ h∈S, h≠j → h≠k → n h=0 := by
  let T := S.filter fun j => n j≠0
  have one {j} (mem : j∈T) : n j=1 := by
    obtain ⟨hj,nonzero⟩ := Finset.mem_filter.mp mem
    have h := Finset.single_le_sum (f:=fun l => (n l)^2) (fun l _ => Nat.zero_le _) hj
    rw [eqn] at h
    by_contra neq
    have : 2≤n j := by omega
    nlinarith only [Nat.mul_self_le_mul_self this,h]
  have eq : T.card=2 := by
    calc
      _ = ∑ j∈T,(n j)^2 := by
        symm
        calc
          _ = ∑ _j∈T,(1:ℕ) := Finset.sum_congr rfl fun j hj => by rw [one hj];norm_num
          _ = _ := by simp
      _ = ∑ j∈S,(n j)^2 := Finset.sum_subset (Finset.filter_subset ..) fun j hj hjT => by
        have : n j=0 := by simpa [T,hj] using hjT
        simp [this]
      _ = _ := eqn
  obtain ⟨j,k,ne,eq⟩ := Finset.card_eq_two.mp eq
  have H : j∈T := eq ▸ Finset.mem_insert_self ..
  have K : k∈T := by simp [eq]
  refine ⟨j,(Finset.mem_filter.mp H).1,k,(Finset.mem_filter.mp K).1,ne,one H,one K,?_⟩
  intro l mem lj lk
  by_contra nz
  have hl : l∈T := Finset.mem_filter.mpr ⟨mem,nz⟩
  simp [eq,lj,lk] at hl

private theorem sign_of_square_re_one {z : ℂ} (unit : ‖z‖=1) (h : (z^2).re=1) :
    z=1 ∨ z= -1 := by
  have norm : ‖z^2‖=1 := by rw [norm_pow,unit,one_pow]
  have im := Complex.abs_re_eq_norm.mp (by simp [h,norm] : |(z^2).re|=‖z^2‖)
  exact sq_eq_one_iff.mp (Complex.ext (by simpa using h) (by simpa using im))

/-- In DPP Proposition 3.2, the low rows have twist one. The first moment
vanishes and the second moment has maximal absolute value. The two extra
rows thus have twists +1 and −1 and dimensions one and half of D. -/
theorem involution_extra_row_dimensions {W D a b : ℝ} {z t : ℂ}
    (wpos : 0<W) (apos : 0<a) (bpos : 0<b) (zc : ‖z‖=1) (tc : ‖t‖=1)
    (defect : D/2-W=1) (total : W+a+b=D)
    (first : W+a*z.re+b*t.re=0)
    (second : W+a*(z^2).re+b*(t^2).re=D ∨ W+a*(z^2).re+b*(t^2).re= -D) :
    (a=1 ∧ z=1 ∧ b=D/2 ∧ t= -1) ∨ (b=1 ∧ t=1 ∧ a=D/2 ∧ z= -1) := by
  have r {u : ℂ} (cu : ‖u‖=1) : -1≤(u^2).re ∧ (u^2).re≤1 := by
    have eq : ‖u^2‖=1 := by rw [norm_pow,cu,one_pow]
    rw [←eq]
    exact abs_le.mp (Complex.abs_re_le_norm (u^2))
  have hz := r zc
  have ht := r tc
  have lza := mul_le_mul_of_nonneg_left hz.1 apos.le
  have ltb := mul_le_mul_of_nonneg_left ht.1 bpos.le
  have uza := mul_le_mul_of_nonneg_left hz.2 apos.le
  have utb := mul_le_mul_of_nonneg_left ht.2 bpos.le
  have maximal := second.resolve_right (by intro neg;linarith)
  have zs : (z^2).re=1 := by
    apply le_antisymm hz.2
    by_contra! h
    linarith only [maximal,total,utb,mul_lt_mul_of_pos_left h apos]
  have ts : (t^2).re=1 := by
    apply le_antisymm ht.2
    by_contra! h
    linarith only [maximal,total,uza,mul_lt_mul_of_pos_left h bpos]
  rcases sign_of_square_re_one zc zs with rfl | rfl <;>
    rcases sign_of_square_re_one tc ts with rfl | rfl <;> norm_num at first ⊢
  · linarith
  · exact ⟨by linarith,by linarith⟩
  · exact ⟨by linarith,by linarith⟩
  · linarith

end CatLib
