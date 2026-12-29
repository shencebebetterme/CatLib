/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:53:05 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.PairBounds

/-!
# A second pair of conjugate irrational codegrees

This module carries out the real inequalities and the unit trace
argument in §12.1 of S. Palcoux, *Grothendieck rings of complex
fusion categories: rank 5*. Each quadratic unit equation comes from
the general `QuadraticCharacter.complementary_unit` theorem. Only
small traces are enumerated.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open QuadraticCharacter

variable {c : ℕ}

/-- The second pair leaves only discriminant five and a rational
codegree at least four. -/
theorem two_pairs_discr (P H : ConjugatePair c)
    (ps : 4*c ≤ P.trace) (hs : 2*c ≤ H.trace)
    (proj : P.gap^2 + H.gap^2 ≤ 1/(c:ℝ))
    (disc : c ∈ smallDiscriminants ∨ 26 ≤ c)
    {f : ℕ} (lower : 3 ≤ f) (three : f = 3 → 12 ≤ c)
    (mass : P.mass+H.mass = 1-1/(f:ℝ)) : c = 5 ∧ 4 ≤ f := by
  have dp := discr_split disc
  have pos : 0 < (c:ℝ) := Nat.cast_pos.mpr (by omega)
  have proj' := (le_div_iff₀ pos).mp proj
  have a := mass_sq_le (j:=1) P (by omega)
  have b := mass_sq_le (j:=2) H (by omega)
  norm_num at a b
  have cut (k : ℕ) (hk : k ≤ c) :
      (k:ℝ)*(P.mass^2+H.mass^2) - P.mass - 2*H.mass ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hk)
      (add_nonneg (sq_nonneg P.mass) (sq_nonneg H.mass))
    linarith only [a,b,h,proj']
  have four : 4 ≤ f := by
    by_contra! h
    have e : f = 3 := by omega
    rw [e] at mass
    norm_num at mass
    have t := cut 12 (three e)
    norm_num at t
    linarith only [mass,t,sq_nonneg (P.mass - 5/16),sq_nonneg (H.mass - 17/48)]
  refine ⟨?_,four⟩
  by_contra h
  have t := cut 8 (by omega)
  have cap : 1/(f:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast four)
  norm_num at t
  linarith only [mass,t,cap,sq_nonneg (P.mass - 11/32),sq_nonneg (H.mass - 13/32)]

/-- The trace and coefficient of the unit `P.hi / P.lo`. -/
def UnitEquation (P : ConjugatePair c) : Prop :=
  ∃ u v : ℕ, (u:ℝ) = P.hi/P.lo + P.lo/P.hi ∧ 3 ≤ u ∧ 0 < v ∧ u^2 = 4+c*v^2

private theorem unit_values {u v : ℕ} (lo : 3 ≤ u) (eq : u^2 = 4 + 5*v^2) :
    u = 3 ∨ u = 7 ∨ 18 ≤ u := by
  by_cases e : 18 ≤ u
  · exact Or.inr (Or.inr e)
  have b : v ≤ 7 := by
    by_contra! h
    nlinarith only [eq,Nat.pow_le_pow_left (show u ≤ 17 by omega) 2,
      Nat.pow_le_pow_left (show 8 ≤ v by omega) 2]
  have cert : ∀ x : Fin 18, ∀ y : Fin 8, 3 ≤ x.val →
      x.val^2 = 4 + 5*y.val^2 → x.val = 3 ∨ x.val = 7 := by decide +kernel
  exact (cert ⟨u,by omega⟩ ⟨v,by omega⟩ lo eq).imp_right Or.inl

private def LargeGap (P : ConjugatePair 5) := 4/5*P.mass^2 ≤ P.gap^2

private theorem UnitEquation.split {P : ConjugatePair 5} (a : UnitEquation P) :
    (P.mass*P.trace = 5 ∧ P.trace^2 = 5*P.norm) ∨
    (P.mass*P.trace = 9 ∧ 3 ∣ P.trace ∧ P.gap^2 = 5/9*P.mass^2) ∨ LargeGap P := by
  obtain ⟨u,v,h,lo,_,pell⟩ := a
  have r := P.trace_sq h
  have t := P.mass_trace h
  have g := P.gap_sq_weight h
  rcases unit_values lo pell with rfl|rfl|b
  · exact Or.inl ⟨by norm_num at t; exact t,r⟩
  · have d : 3 ∣ P.trace^2 := by rw [r]; omega
    exact Or.inr (Or.inl ⟨by norm_num at t; exact t,Nat.prime_three.dvd_of_dvd_pow d,
      by norm_num at g; exact g⟩)
  · right; right
    unfold LargeGap
    rw [g]
    have cap : (18:ℝ) ≤ u := by exact_mod_cast b
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    linarith only [cap]


variable {P H : ConjugatePair 5}

private theorem LargeGap.mass_lt (g : LargeGap P) (h : P.gap^2 < 1/5) :
    P.mass < 1/2 := by
  unfold LargeGap at g
  by_contra! k
  linarith only [h,g,pow_le_pow_left₀ (by norm_num) k 2]

private theorem mixed_impossible (a : P.mass ≤ 3/10)
    (b : P.gap^2 = 5/9*P.mass^2) (g : LargeGap H)
    (total : 3/4 ≤ P.mass+H.mass) (proj : P.gap^2+H.gap^2 ≤ 1/5) : False := by
  unfold LargeGap at g
  linarith only [a,b,g,total,proj,sq_nonneg (P.mass - 3/10),sq_nonneg (H.mass - 9/20)]

private theorem perron_ranges (u : UnitEquation P) (ps : 20 ≤ P.trace) (d : 5 ∣ P.trace) :
    P.mass ≤ 1/4 ∨ (P.mass ≤ 3/10 ∧ P.gap^2 = 5/9*P.mass^2) ∨ LargeGap P := by
  rcases u.split with ⟨a,_⟩ | ⟨a,b,g⟩ | h
  · left
    have h : (20:ℝ) ≤ P.trace := by exact_mod_cast ps
    linarith only [a,mul_le_mul_of_nonneg_left h P.mass_pos.le]
  · have h : (30:ℝ) ≤ P.trace := by exact_mod_cast (show 30 ≤ P.trace by omega)
    exact Or.inr (Or.inl ⟨by linarith only [a,mul_le_mul_of_nonneg_left h P.mass_pos.le],g⟩)
  · exact Or.inr (Or.inr h)

private theorem perron_lt_half (u : UnitEquation P) (ps : 20 ≤ P.trace) (d : 5 ∣ P.trace)
    (bound : P.gap^2 < 1/5) : P.mass < 1/2 := by
  rcases perron_ranges u ps d with a | ⟨a,_⟩ | g
  · linarith only [a]
  · linarith only [a]
  · exact g.mass_lt bound

private theorem complement_unit (pu : UnitEquation P) (ps : 20 ≤ P.trace) (pd : 5 ∣ P.trace)
    (hu : UnitEquation H) (hs : 10 ≤ H.trace) (hd : 5 ∣ H.trace)
    (pg : 0 < P.gap) (hg : 0 < H.gap)
    (total : 3/4 ≤ P.mass+H.mass) (proj : P.gap^2+H.gap^2 ≤ 1/5) :
    H.mass*H.trace = 5 ∧ H.trace^2 = 5*H.norm ∧ H.trace < 20 := by
  have p := perron_lt_half pu ps pd (by linarith only [proj,sq_pos_of_pos hg])
  have h : H.gap^2 < 1/5 := by linarith only [proj,sq_pos_of_pos pg]
  rcases hu.split with ⟨a,b⟩|⟨a,b,g⟩|g
  · refine ⟨a,b,?_⟩
    by_contra! k
    have t : (20:ℝ) ≤ H.trace := by exact_mod_cast k
    linarith only [a,mul_le_mul_of_nonneg_left t H.mass_pos.le,total,p]
  · have t : 30 ≤ H.trace := by
      by_contra! k
      rw [show H.trace = 15 by omega] at a
      norm_num at a
      have v : H.mass = 3/5 := by linarith only [a]
      rw [v] at g
      linarith only [g,h]
    have q : (30:ℝ) ≤ H.trace := by exact_mod_cast t
    have cap : H.mass ≤ 3/10 := by linarith only [a,mul_le_mul_of_nonneg_left q H.mass_pos.le]
    rcases perron_ranges pu ps pd with e | ⟨e,_⟩ | w
    · linarith only [cap,e,total]
    · linarith only [cap,e,total]
    · exact (mixed_impossible cap g w (by linarith only [total]) (by linarith only [proj])).elim
  · rcases perron_ranges pu ps pd with e | ⟨e,k⟩ | w
    · linarith only [g.mass_lt h,total,e]
    · exact (mixed_impossible e k g total proj).elim
    · unfold LargeGap at g w
      linarith only [g,w,total,proj,sq_nonneg (P.mass-3/8),sq_nonneg (H.mass-3/8)]


/-- The only surviving possibilities for the second pair have trace
ten or fifteen. In the latter case the remaining character has
codegree four and `720` divides the norm of the global dimension. -/
theorem two_pairs {P H : ConjugatePair c} (disc : c = 5)
    (pu : UnitEquation P) (ps : 4*c ≤ P.trace) (pd : c ∣ P.trace)
    (hu : UnitEquation H) (hs : 2*c ≤ H.trace) (hd : c ∣ H.trace)
    (pg : 0 < P.gap) (hg : 0 < H.gap)
    {f : ℕ} (lo : 4 ≤ f) (mass : P.mass+H.mass = 1-1/(f:ℝ))
    (proj : P.gap^2+H.gap^2 ≤ 1/(c:ℝ)) (div : f^2 ∣ P.norm) (norm : H.norm ∣ P.norm) :
    H.trace = 10 ∧ H.coeff = 2 ∨
      H.norm = 45 ∧ H.mass = 1/3 ∧ f = 4 ∧ P.mass = 5/12 ∧ 720 ∣ P.norm := by
  subst c
  norm_num at ps hs proj
  have total : 3/4 ≤ P.mass+H.mass := by
    have t : 1/(f:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast lo)
    linarith only [t,mass]
  obtain ⟨a,b,small⟩ := complement_unit pu ps pd hu hs hd pg hg total proj
  have h : P.gap^2 < 1/5 := by linarith only [proj,sq_pos_of_pos hg]
  rcases (show H.trace = 10 ∨ H.trace = 15 by omega) with t|t
  · left
    have d := H.discriminant
    rw [t] at d b
    refine ⟨t,?_⟩
    nlinarith only [d,b]
  · right
    rw [t] at a b
    norm_num at a b
    have n : H.norm = 45 := by omega
    have r : H.mass = 1/3 := by linarith only [a]
    rw [n] at norm
    rw [r] at mass
    have k : f ≤ 5 := by
      by_contra! six
      have u : 1/(f:ℝ) ≤ 1/6 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast six)
      linarith only [u,mass,perron_lt_half pu ps pd h]
    rcases (show f = 4 ∨ f = 5 by omega) with rfl|rfl
    · norm_num at mass div
      exact ⟨n,r,rfl,by linarith only [mass],by omega⟩
    · norm_num at mass div
      have m : P.mass = 7/15 := by linarith only [mass]
      have nc : (225:ℝ) ≤ P.norm := by
        have := P.norm_pos
        exact_mod_cast (show 225 ≤ P.norm by omega)
      have e := P.mass_sq
      rw [m] at e
      have u := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num) nc
      linarith only [h,e,u]

theorem no_norm_forty_five {P : ConjugatePair c} (ord : P.lo < P.hi) (mass : P.mass = 5/12)
    (div : 720 ∣ P.norm) {y : ℝ} (bound : y^2*P.hi ≤ 5)
    (joint : 4*P.gap + 1/6 - 2*y ≤ 3/Real.sqrt 5) : False := by
  have n : (720:ℝ) ≤ P.norm := by exact_mod_cast Nat.le_of_dvd P.norm_pos div
  have gap : 2/5 ≤ P.gap := by
    apply le_of_sq_le_sq _ P.gap_nonneg
    have z := P.mass_sq
    rw [mass] at z
    have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by norm_num) n
    linarith only [z,b]
  have t := P.mass_norm
  rw [mass,P.sum] at t
  have size : 150 ≤ P.hi := by linarith only [t,n,ord]
  have k : y ≤ 1/5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [bound,mul_le_mul_of_nonneg_left size (sq_nonneg y)]
  have u : 3/Real.sqrt 5 ≤ 27/20 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [gap,k,u,joint]

end CatLib.RankFive.Quadratic
