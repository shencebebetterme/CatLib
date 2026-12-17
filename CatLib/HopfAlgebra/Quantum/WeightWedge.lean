/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:35:07 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightWord
public import CatLib.HopfAlgebra.Quantum.MinusculeSpecialization
public import CatLib.HopfAlgebra.Quantum.WedgePermutations

/-! # Quantum alternating tensors of selected weight vectors

Alternate a list of distinct letters with coefficients
`(-q⁻¹)^(inversions σ)`. For a paired node the two possible orders
of the active letters cancel. The proof works directly with vectors
and never divides by a quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open MinusculeOrbit Wedge Equiv
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] [CharZero k] {D : Datum k ι}
  (X : WeightModule D) {m : ℕ} (v : Fin m → X.Index)

local notation "T" => X.tensorPower m

/-- The unnormalized quantum alternating tensor. -/
def wedge : (T).obj.V :=
  ∑ σ : Perm (Fin m), (-(D.q : k)⁻¹) ^ inversions σ • X.word (v ∘ σ)

theorem wedge_ne_zero (hv : Function.Injective v) : X.wedge v ≠ 0 := by
  let B := (T).p.basis
  have he : B.repr (X.wedge v) (X.wordIndex v) = 1 := by
    rw [wedge, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [inversions_one, pow_zero, one_smul]
      change B.repr (B (X.wordIndex v)) (X.wordIndex v) = 1
      simp
    · intro σ _ hσ
      have ne : X.wordIndex (v ∘ σ) ≠ X.wordIndex v := by
        intro e
        apply hσ
        exact Equiv.ext fun j => hv (congrFun (X.wordIndex_injective e) j)
      rw [map_smul, Finsupp.smul_apply, word, B.repr_self, Finsupp.single_apply,
        ite_eq_right ne, smul_zero]
  intro h
  rw [h, map_zero, Finsupp.zero_apply] at he
  exact zero_ne_one he

theorem wedge_weight :
    HasWeight D (T).obj (∑ j, X.p.degree (v j)) (X.wedge v) := by
  intro i
  rw [wedge, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h := X.word_weight (v ∘ σ) i
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun j => X.p.degree (v j))] at h
  rw [map_smul, h, smul_comm]

theorem wedge_proj :
    (T).p.proj (∑ j, X.p.degree (v j)) (X.wedge v) = X.wedge v := by
  rw [wedge, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul, word, WeightBasis.proj_basis, X.word_degree, ite_eq_left]
  exact Equiv.sum_comp σ (fun j => X.p.degree (v j))

/-- Each selected basis vector lies on a string of length at most one
in direction `i`. No assumption is made on the unselected vectors. -/
def ShortLetters (i : ι) : Prop :=
  ∀ s, ∀ j, ∀ (n : ℕ), (if X.p.degree (v j) i = source s then 1 else 0) < n →
    X.obj.ρ (dp D s i n) (X.p.basis (v j)) = 0

/-- Bounds on the number of active letters imply all higher vanishing relations. -/
theorem wedge_killed (s : Half) (i : ι) (hv : X.ShortLetters v i) (n : ℕ)
    (h : (∑ j, if X.p.degree (v j) i = source s then 1 else 0) < n) :
    (T).obj.ρ (dp D s i n) (X.wedge v) = 0 := by
  rw [wedge, map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have hn : (∑ j, if X.p.degree ((v ∘ σ) j) i = source s then 1 else 0) < n :=
    (Equiv.sum_comp σ (fun j => if X.p.degree (v j) i = source s then 1 else 0)).trans_lt h
  rw [map_smul, X.word_killed s i (v ∘ σ) n
    (bound := fun j => if X.p.degree ((v ∘ σ) j) i = source s then 1 else 0)
    (fun j => hv s (σ j)) hn, smul_zero]

private def replaceLetter (a b : Fin m) (σ : Perm (Fin m)) (j : Fin m) :=
  if σ j = a then v b else v (σ j)

private def expPair (s : Half) (a b : Fin m) (σ : Perm (Fin m)) : ℤ :=
  match s with
  | .pos => if σ.symm a < σ.symm b then 1 else 0
  | .neg => if σ.symm b < σ.symm a then 1 else 0

private theorem pair_action (s : Half) (i : ι) (a b : Fin m)
    (hb : X.p.degree (v b) i = -source s)
    (hv : X.ShortLetters v i)
    (hr : X.obj.ρ (dp D s i 1) (X.p.basis (v a)) = X.p.basis (v b))
    (hz : ∀ j, j ≠ a → j ≠ b → X.p.degree (v j) i = 0) (σ : Perm (Fin m)) :
    (T).obj.ρ (dp D s i 1) (X.word (v ∘ σ)) =
      weight (D.param i) (expPair s a b σ) • X.word (replaceLetter X v a b σ) := by
  have he : X.slotExp s i (v ∘ σ) (σ.symm a) = expPair s a b σ := by
    rw [slotExp, Finset.sum_eq_single_of_mem (σ.symm b) (Finset.mem_univ _)]
    · cases s <;> simp [expPair, leftExp, rightExp, hb, source]
      omega
    · intro j _ hj
      by_cases h : j = σ.symm a
      · simp [h]
      have e := hz (σ j) (mt σ.eq_symm_apply.mpr h) (mt σ.eq_symm_apply.mpr hj)
      cases s <;> simp [e, leftExp, rightExp]
  rw [← he]
  refine X.step_word s i _ _ (σ.symm a) ?_ ?_
  · simp [replaceLetter, hr]
  intro j hj
  have h : σ j ≠ a := mt σ.eq_symm_apply.mpr hj
  refine ⟨?_,by simp [replaceLetter, h]⟩
  intro n hn
  apply hv s (σ j) n
  have hn' : X.p.degree (v (σ j)) i ≠ source s := by
    by_cases g : σ j = b
    · rw [g, hb]
      cases s <;> decide
    rw [hz (σ j) h g]
    cases s <;> decide
  rwa [ite_eq_right hn']

/-- A pair of consecutive letters joined by a simple arrow is invariant
for the corresponding rank-one quantum group. -/
theorem wedge_pair (i : ι) (hi : D.param i = D.q) (a b : Fin m) (hab : a.val + 1 = b.val)
    (ha : X.p.degree (v a) i = 1) (hb : X.p.degree (v b) i = -1)
    (hv : X.ShortLetters v i)
    (hr : X.obj.ρ (dp D .neg i 1) (X.p.basis (v a)) = X.p.basis (v b))
    (inv : X.obj.ρ (dp D .pos i 1) (X.p.basis (v b)) = X.p.basis (v a))
    (hz : ∀ j, j ≠ a → j ≠ b → X.p.degree (v j) i = 0) (s : Half) :
    (T).obj.ρ (dp D s i 1) (X.wedge v) = 0 := by
  rw [wedge, map_sum]
  simp only [map_smul]
  apply alternating_zero _ _ hab
  intro σ hs
  have rep (x y : Fin m) :
      replaceLetter X v x y (σ.trans (swap x y)) = replaceLetter X v x y σ := by
    funext j
    simp only [replaceLetter, Equiv.trans_apply, swap_apply_def]
    split_ifs <;> grind
  have cancel (u : (T).obj.V) :
      weight (D.param i) 0 • u + (-(D.q : k)⁻¹) • (weight (D.param i) 1 • u) = 0 := by
    rw [hi, weight_zero, one_smul, smul_smul, weight, zpow_one, neg_mul,
      inv_mul_cancel₀ D.q.ne_zero, neg_one_smul, add_neg_cancel]
  cases s with
  | pos =>
    have act := X.pair_action v .pos i b a (by simpa [source] using ha) hv inv
      (fun j x y => hz j y x)
    rw [act, act, swap_comm a b, rep]
    simpa [expPair, hs, not_lt_of_ge hs.le] using cancel (X.word (replaceLetter X v b a σ))
  | neg =>
    have act := X.pair_action v .neg i a b hb hv hr hz
    rw [act, act, rep]
    simpa [expPair, hs, not_lt_of_ge hs.le] using cancel (X.word (replaceLetter X v a b σ))

end CatLib.QuantumGroup.Lusztig.WeightModule
