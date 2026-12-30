/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:32:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ForwardTraceField
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Low-degree determination using Rankin–Selberg moments

Compare the diagonal L-function with the one obtained by conjugating
its first factor. Use a curve through a point of large degree m+b and
a point of degree b with nonzero trace. A pole gives a constant twist,
trivial in degree b. In degree m the known traces make the two moments
equal. For m large the diagonal moment is too large to come from the
zeros alone, so the other L-function has a pole and the twist is
trivial in degree m too.

The reciprocal zeros need only have norm at most √q. Their number may
grow linearly with the degree. The curve can depend on the point.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Filter Topology

variable {q : ℝ} {m b C : ℕ} {z : ℂ}

def powerSum (s : Multiset ℂ) (m : ℕ) : ℂ := (s.map (· ^ m)).sum

theorem norm_powerSum_le {r : ℝ} {s : Multiset ℂ} (h : ∀ a ∈ s, ‖a‖ ≤ r) (m : ℕ) :
    ‖powerSum s m‖ ≤ s.card * r ^ m := by
  induction s using Multiset.induction_on with
  | empty => simp [powerSum]
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    change ‖((a ::ₘ s).map (· ^ m)).sum‖ ≤ _
    rw [Multiset.map_cons,Multiset.sum_cons]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha m) hs

/-- The partial L-function identity at a single positive exponent. -/
structure PolarSum (q : ℝ) (C m : ℕ) (z : ℂ) where
  zeros : Multiset ℂ
  poles : Multiset ℂ
  formula : z = powerSum poles m - powerSum zeros m
  bound : ∀ a ∈ zeros, ‖a‖ ≤ √q
  size : zeros.card ≤ C * m

namespace PolarSum

theorem small (h : PolarSum q C m z) :
    ‖powerSum h.zeros m‖ ≤ (C : ℝ) * m * √q ^ m := by
  refine (norm_powerSum_le h.bound m).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast h.size

theorem threshold (hq : 1 < q) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, 2 * ((C : ℝ) * m * √q ^ m) < q ^ m := by
  have pos : 0 < q := by linarith
  have lt : √q / q < 1 := by
    rw [div_lt_one pos,Real.sqrt_lt pos.le pos.le]
    nlinarith
  have u := (tendsto_self_mul_const_pow_of_lt_one (by positivity) lt).const_mul (2 * (C : ℝ))
  rw [mul_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds zero_lt_one)] with m h
  change 2 * (C : ℝ) * (m * (√q / q) ^ m) < 1 at h
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at h
  linarith

theorem large (hq : 0 < q) (h : PolarSum q C m z)
    (main : (q : ℂ) ∈ h.poles)
    (same : ∀ a ∈ h.poles, a^m = (q : ℂ)^m)
    (cut : 2 * ((C : ℝ) * m * √q ^ m) < q ^ m) :
    (C : ℝ) * m * √q ^ m < ‖z‖ := by
  have big : q ^ m ≤ ‖powerSum h.poles m‖ := by
    have pos : 1 ≤ h.poles.card :=
      Multiset.card_pos.mpr (fun e => by rw [e] at main; exact Multiset.notMem_zero _ main)
    have e : powerSum h.poles m = h.poles.card • (q : ℂ)^m := by
      unfold powerSum
      rw [Multiset.map_congr rfl (show ∀ a ∈ h.poles, a^m = (fun _ : ℂ => (q : ℂ)^m) a from same)]
      simp
    rw [e,nsmul_eq_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hq]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos)
  have t := norm_add_le z (powerSum h.zeros m)
  rw [← eq_add_of_sub_eq h.formula.symm] at t
  linarith [h.small]

theorem detects (hq : 0 < q) (h k : PolarSum q C m z)
    (main : (q : ℂ) ∈ h.poles)
    (same : ∀ a ∈ h.poles, a^m = (q : ℂ)^m)
    (cut : 2 * ((C : ℝ) * m * √q ^ m) < q ^ m) :
    z ≠ 0 ∧ ∃ a, a ∈ k.poles := by
  have big := h.large hq main same cut
  refine ⟨norm_pos_iff.mp (lt_of_le_of_lt (by positivity) big),?_⟩
  by_contra! empty
  have nil : k.poles = 0 := Multiset.eq_zero_of_forall_notMem empty
  apply big.not_ge
  rw [k.formula,nil]
  simpa [powerSum] using k.small

end PolarSum

/-- On a test curve, the two sums agree if the first factor is
unchanged in smaller degrees. Each pole of the mixed sum comes from
a twist that fixes the trace at the auxiliary point. -/
structure RankinComparison (q : ℝ) (C b m : ℕ) (x y : ℂ) where
  moment : ℂ
  diagonal : PolarSum q C m moment
  mixed : PolarSum q C m moment
  pole : (q : ℂ) ∈ diagonal.poles
  period : ∀ a ∈ diagonal.poles, a^m = (q : ℂ)^m
  twist : ∀ a ∈ mixed.poles, ∃ c : ℂ, c ^ b = 1 ∧
    c ^ m * moment = moment ∧ y = c ^ (m+b) * x

theorem RankinComparison.fixed {x y : ℂ} (hq : 0 < q) (h : RankinComparison q C b m x y)
    (cut : 2 * ((C : ℝ) * m * √q ^ m) < q ^ m) : y = x := by
  obtain ⟨nz,a,ha⟩ := h.diagonal.detects hq h.mixed h.pole h.period cut
  obtain ⟨c,cb,eq,e⟩ := h.twist a ha
  have cm : c ^ m = 1 := mul_right_cancel₀ nz (eq.trans (one_mul _).symm)
  rw [e,pow_add,cb,cm,one_mul,one_mul]

variable {A : Type} [Group A] {X : FrobeniusPoints A} {f : A → ℂ}

/-- One auxiliary degree b for all curves. The growth condition
in PolarSum is only needed for sufficiently large m. -/
def FrobeniusPoints.RankinTests (X : FrobeniusPoints A) (f : A → ℂ) : Prop :=
  ∃ (q : ℝ) (C b : ℕ), 1 < q ∧ 0 < b ∧ ∀ᶠ m in atTop,
    ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ i : ℕ, 0 < i → i < m+b → ∀ y ∈ X.points i, σ (f y) = f y) →
    ∀ x ∈ X.points (m+b), f x ≠ 0 →
      Nonempty (RankinComparison q C b m (f x) (σ (f x)))

theorem FrobeniusPoints.RankinTests.determined (h : X.RankinTests f) :
    X.Determined f := by
  obtain ⟨q,C,b,hq,_,test⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (test.and (PolarSum.threshold hq C))
  filter_upwards [eventually_ge_atTop (N+b)] with n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+b := ⟨n-b,by omega⟩
  obtain ⟨data,cut⟩ := hN m (by omega)
  intro σ fixed x hx
  by_cases eq : f x = 0
  · rw [eq,map_zero]
  obtain ⟨cmp⟩ := data σ fixed x hx eq
  exact cmp.fixed (zero_lt_one.trans hq) cut

end CatLib.Frobenius.External.Companion
