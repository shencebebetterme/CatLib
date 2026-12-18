/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:51:31 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Words
public import Mathlib.GroupTheory.PGroup

/-! # Pure braids over finite p-groups -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {G : Type*} [Group G]

/-- Changing the starting point of a strand does not change its current degree. -/
def rebase (z : Fin n → G) (w : Word G n) : Word G n :=
  fun j => (z j * (w j).1 * (z j)⁻¹, z j * (w j).2)

@[simp] theorem degree_rebase (z : Fin n → G) (w : Word G n) (j : Fin n) :
    degree (rebase z w j) = degree (w j) := by
  simp [degree,rebase,rightConjugation,mul_assoc]

theorem run_rebase (b : Script n) (z : Fin n → G) (w : Word G n) :
    run G n b (rebase z w) = rebase (fun j => z ((ends n b)⁻¹ j)) (run G n b w) := by
  induction b using FreeGroup.induction_on generalizing w z with
  | one => simp
  | of i =>
    funext j
    rw [run_of, ends_of, step_apply, degree_rebase]
    by_cases hj : j = lo i
    · subst j
      simp [rebase,advance,exchange,mul_assoc]
    · simp [rebase,exchange,hj]
  | inv_of i ih =>
    apply (run G n (.of i)).injective
    rw [map_inv,← Equiv.Perm.mul_apply,mul_inv_cancel,ih,← Equiv.Perm.mul_apply,
      mul_inv_cancel,map_inv,inv_inv]
    simp
  | mul a b ha hb =>
    rw [map_mul,Equiv.Perm.mul_apply,hb,ha,map_mul,mul_inv_rev]
    rfl

theorem run_iterate (b : Script n) (hb : ends n b = 1) (z : Fin n → G) (w : Word G n)
    (e : run G n b w = rebase z w) (m : ℕ) :
    run G n (b^m) w = rebase (z^m) w := by
  induction m with
  | zero => simp [rebase,funext_iff]
  | succ m ih =>
    rw [pow_succ,map_mul,Equiv.Perm.mul_apply,e,run_rebase,ih,map_pow,hb,one_pow,inv_one]
    funext j
    simp [rebase,pow_succ',mul_assoc]

theorem central_period [Finite G] (b : Script n) (hb : ends n b = 1)
    (hq : run (G ⧸ Subgroup.center G) n b = 1) :
    run G n (b ^ Nat.card G) = 1 := by
  apply Equiv.ext; intro w
  let z (j : Fin n) := (run G n b w j).2 * (w j).2⁻¹
  have hz (j : Fin n) : z j ∈ Subgroup.center G := by
    rw [← QuotientGroup.eq_one_iff]
    have e := congrArg (fun a => (a j).2)
      (run_project (QuotientGroup.mk' (Subgroup.center G)) b w)
    rw [hq] at e
    change QuotientGroup.mk (w j).2 = QuotientGroup.mk (run G n b w j).2 at e
    unfold z
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, mul_inv_cancel]
  have eq : run G n b w = rebase z w := by
    funext j
    apply Prod.ext
    · rw [run_fst,hb,inv_one]
      change (w j).1 = z j * (w j).1 * (z j)⁻¹
      rw [← Subgroup.mem_center_iff.mp (hz j),mul_inv_cancel_right]
    · simp [rebase,z]
  rw [run_iterate b hb z w eq]
  funext j
  simp [rebase,pow_card_eq_one']

variable {p : ℕ} [Fact p.Prime]

theorem pure_period [Finite G] (hp : IsPGroup p G) (b : Script n) (hb : ends n b = 1) :
    ∃ m : ℕ, run G n (b ^ (p^m)) = 1 := by
  induction hd : Nat.card G using Nat.strong_induction_on generalizing G with
  | h d ih =>
    cases subsingleton_or_nontrivial G with
    | inl hs => exact ⟨0, Subsingleton.elim _ _⟩
    | inr hn =>
      have := hp.center_nontrivial
      have lt : Nat.card (G ⧸ Subgroup.center G) < d := by
        rw [← hd, Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)]
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      obtain ⟨m,hm⟩ := ih _ lt (hp.to_quotient (Subgroup.center G)) rfl
      obtain ⟨l,hl⟩ := hp.exists_card_eq
      refine ⟨m+l,?_⟩
      rw [pow_add,← hl,pow_mul]
      exact central_period _ (by rw [map_pow,hb,one_pow]) hm

end CatLib.TwistedBraid
