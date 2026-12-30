/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:56:58 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Matches
public import CatLib.Classification.RankFour.TwoDTwo.Ordered
import Mathlib.Tactic.LinearCombination

/-! # Recovering admissible spectral data from any normalized realization -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000

namespace Spectrum
open TwelfthRoot
open scoped Classical

variable {M : Matrices} {t : ℂ} {X : Spectrum}


private theorem root_eq {b : Bool} (h : phase (minus b) = M.sign) :
    M.root = phase (if b then 3 else 0) := by
  unfold Matrices.root
  rw [← h]
  cases b <;> norm_num [phase_minus]

private theorem odd_bit (s : M.Normal t) {b : Bool} (h : phase (minus b) = M.sign) (j : Bool) :
    ∃ z : Bool, phase ((if b then 3 else 0) + minus z) = M.χ (true,j) := by
  have v : phase (if b then 3 else 0) ^ 2 = M.sign := by
    rw [← h]
    cases b <;> simp [phase_minus,Complex.I_sq]
  have d : M.χ (true,j) ^ 2 = phase (if b then 3 else 0) ^ 2 := by
    rw [v,pow_two,s.χ_sq]
    rfl
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ d with a | a
  · exact ⟨false,by rw [add,phase_minus,a]; simp⟩
  exact ⟨true,by rw [add,phase_minus,a]; simp⟩

theorem exists_matches (s : M.Normal t) : ∃ X : Spectrum, X.Matches M t := by
  obtain ⟨l,hl⟩ := sign_bit s.laws.sign_mul
  obtain ⟨b,hb⟩ := sign_bit s.laws.eta_mul
  obtain ⟨r,hr⟩ := sign_bit s.square
  obtain ⟨c,hc⟩ := sign_bit (x := M.χ (false,true)) (s.χ_sq _)
  obtain ⟨j,hj⟩ := odd_bit s hl false
  obtain ⟨k,hk⟩ := odd_bit s hl true
  choose u hu using s.exists_angle
  refine ⟨⟨l,b,r,c,j,k,u⟩,s,hl,hb,hr,?_,hu⟩
  rintro ⟨_|_,_|_⟩
  · exact zero.trans s.first.symm
  · change phase (0 + minus c) = _
    rwa [Nat.zero_add]
  · exact hj
  exact hk

namespace Matches
variable (u : X.Matches M t)
include u

theorem order (o : M.Oriented) : (!X.lower || X.upper) = true := by
  by_contra n
  obtain ⟨lo,hi⟩ : X.lower = true ∧ X.upper = false := by simpa using n
  have e : M.χ (true,true) = M.root := by
    rw [← u.slide,root_eq u.line]
    simp [χ,color,hi,minus]
  have f : M.χ (true,false) = M.root := o e
  rw [← u.slide,root_eq u.line] at f
  simp [χ,color,lo,minus,add] at f
  exact (ne (if X.line then 3 else 0)) (by linear_combination -1/2 * f)

theorem paired (g : Bool) (h : X.cross g = true) :
    X.color (g,true) = (X.color (g,false) ^^ X.skew) ∧ X.angle (g,true) = X.angle (g,false) := by
  have a : M.mate t (g,false) = (g,true) := by rw [← u.mate]; simp [Spectrum.mate,h]
  constructor
  · have k := u.normal.χ_mate (g,false)
    rw [a,← u.slide,← u.slide,← u.skew,χ,χ,add,add,mul_assoc,← minus_xor] at k
    exact minus_injective (mul_left_cancel₀ (ne _) k)
  apply cube_injective
  dsimp only
  rw [u.angle,u.angle,← u.normal.spin_mate (g,false),a]

theorem admissible (o : M.Oriented) : X.admissible = true := by
  rw [Spectrum.admissible,u.order o,Bool.true_and,List.all_eq_true]
  intro g _
  by_cases h : X.cross g = true
  · obtain ⟨a,b⟩ := u.paired g h
    simp [a,b]
  simp [h]

end Matches
end Spectrum
end CatLib.RankFour.TwoDTwo
