/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:43:43 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Surgery

/-! # The three center families and their dimension-weighted twist powers -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Lens
open Bicharacter
open scoped Classical ComplexConjugate
attribute [local instance] Bicharacter.refinementCount
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ) (τ σ : ℂ)
    [IsParameterPair χ τ] [IsParameterPair ψ σ]
local notation "N" => (Fintype.card A : ℂ)

/-- The external center computation used in §1.2. A linear ordering
selects representatives of the unordered pairs. -/
structure CenterData [LinearOrder A] {I : Type*} (dim twist : I → ℂ) where
  labels : ((A × Bool) ⊕ {p : A × A // p.1 < p.2} ⊕ (Refinements χ × Bool)) ≃ I
  delta : Refinements χ → ℂ
  sq : ∀ q, delta q ^ 2 = square χ τ q
  invertible : ∀ a b, let i := labels (.inl (a,b))
                      dim i = 1 ∧ twist i = (χ a a : ℂ)⁻¹
  pair : ∀ p, let i := labels (.inr (.inl p))
              dim i = 2 ∧ twist i = (χ p.val.1 p.val.2 : ℂ)⁻¹
  other : ∀ q b, let i := labels (.inr (.inr (q,b)))
                 dim i ^ 2 = (N) ∧ twist i = if b then delta q else -delta q

omit [AddCommGroup A] in
private theorem triangular [LinearOrder A] (f : A → A → ℂ) (sym : ∀ a b, f a b = f b a) :
    (∑ a, 2 * f a a) + (∑ p : {p : A × A // p.1 < p.2}, 4 * f p.val.1 p.val.2) =
      2 * ∑ a, ∑ b, f a b := by
  let g (p : A × A) := if p.1 < p.2 then 4 * f p.1 p.2 else 0
  have e : ∑ p, g p = ∑ p : {p : A × A // p.1 < p.2}, 4 * f p.val.1 p.val.2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun p : A × A => p.1 < p.2)]
    rw [Finset.sum_eq_zero (f := fun p : {p : A × A // ¬p.1 < p.2} => g p) (fun p _ =>
      ite_eq_right p.property),add_zero]
    exact Finset.sum_congr rfl fun p _ => ite_eq_left p.property
  rw [← e,Fintype.sum_prod_type]
  have s : ∑ a, ∑ b, g (a,b) = ∑ a, ∑ b, g (b,a) := Finset.sum_comm
  have d (a : A) : 2 * f a a = ∑ b, if a=b then 2 * f a b else 0 := by simp
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [mul_add,two_mul (∑ a, ∑ b, g (a,b))]
  conv_lhs => rhs; rhs; rw [s]
  simp_rw [d,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h|h|h
  · simp [g,h,h.ne,not_lt_of_ge h.le]; ring
  · subst b; simp [g]
  · simp [g,h,h.ne',not_lt_of_ge h.le,sym b a]; ring

private theorem pair_powers (x y : ℂ) (e : x^2=y^2) (j : ℕ) :
    x^j + (-x)^j = y^j + (-y)^j := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with rfl|rfl
  · rfl
  · rw [neg_neg,add_comm]

theorem CenterData.sum [LinearOrder A] {I : Type*} [Fintype I] {dim twist : I → ℂ}
    (D : CenterData χ τ dim twist) (j : ℕ) :
    ∑ i, dim i ^ 2 * twist i ^ j = twistSum χ τ j := by
  let := refinementCount χ
  rw [← D.labels.sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc,twistSum]
  congr 1
  · let f (a b : A) := ((χ a b : ℂ)⁻¹)^j
    refine Eq.trans ?_ (triangular f (fun a b => by
      unfold f
      rw [IsSymmetricBicharacter.symm (χ := χ) a b]))
    rw [Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Fintype.sum_bool,(D.invertible a _).1,(D.invertible a _).2,one_pow,one_mul,
        f,two_mul]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [(D.pair p).1,(D.pair p).2]
      norm_num [f]
  · rw [Fintype.sum_prod_type,defect,Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_bool,(D.other q true).1,(D.other q false).1,(D.other q true).2,
      (D.other q false).2,← mul_add]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    rw [pair_powers _ _ ((D.sq q).trans (root_sq _).symm)]

end CatLib.TambaraYamagami.Lens
