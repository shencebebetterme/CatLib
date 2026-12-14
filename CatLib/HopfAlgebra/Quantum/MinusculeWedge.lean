module

public import CatLib.HopfAlgebra.Quantum.MinusculeWord
public import CatLib.HopfAlgebra.Quantum.WedgePermutations

/-! # Quantum alternating tensors in minuscule modules

Alternate a list of distinct letters with coefficients
`(-q⁻¹)^(inversions σ)`. For a paired node the two possible orders
of the active letters cancel. The proof works directly with vectors
and never divides by a quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.MinusculeOrbit
open Lusztig Wedge Equiv
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι Ω : Type} [Field k] [CharZero k] [Fintype Ω] [DecidableEq Ω]
  (D : Datum k ι) (o : MinusculeOrbit D.A Ω) {m : ℕ} (v : Fin m → Ω)

local notation "T" => o.tensorPower D m

/-- The unnormalized quantum alternating tensor. -/
def wedge : (T).obj.V :=
  ∑ σ : Perm (Fin m), (-(D.q : k)⁻¹) ^ inversions σ • o.word D (v ∘ σ)

theorem wedge_ne_zero (hv : Function.Injective v) : o.wedge D v ≠ 0 := by
  let B := (T).p.basis
  have he : B.repr (o.wedge D v) (o.wordIndex D v) = 1 := by
    rw [wedge, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [inversions_one, pow_zero, one_smul]
      change B.repr (B (o.wordIndex D v)) (o.wordIndex D v) = 1
      simp
    · intro σ _ hσ
      have ne : o.wordIndex D (v ∘ σ) ≠ o.wordIndex D v := by
        intro e
        apply hσ
        exact Equiv.ext fun j => hv (congrFun (o.wordIndex_injective D e) j)
      rw [map_smul, Finsupp.smul_apply, word, B.repr_self, Finsupp.single_apply,
        ite_eq_right ne, smul_zero]
  intro h
  rw [h, map_zero, Finsupp.zero_apply] at he
  exact zero_ne_one he

theorem wedge_weight :
    HasWeight D (T).obj (∑ j, o.label (v j)) (o.wedge D v) := by
  intro i
  rw [wedge, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h := o.word_weight D (v ∘ σ) i
  simp only [Function.comp_apply, Equiv.sum_comp σ (fun j => o.label (v j))] at h
  rw [map_smul, h, smul_comm]

theorem wedge_proj :
    (T).p.proj (∑ j, o.label (v j)) (o.wedge D v) = o.wedge D v := by
  rw [wedge, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul, word, WeightBasis.proj_basis, o.word_degree D, ite_eq_left]
  exact Equiv.sum_comp σ (fun j => o.label (v j))

/-- Bounds on the number of active letters imply all higher vanishing relations. -/
theorem wedge_killed (s : Half) (i : ι) (n : ℕ)
    (h : (∑ j, if o.label (v j) i = source s then 1 else 0) < n) :
    (T).obj.ρ (dp D s i n) (o.wedge D v) = 0 := by
  rw [wedge, map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have hn : (∑ j, if o.label ((v ∘ σ) j) i = source s then 1 else 0) < n :=
    (Equiv.sum_comp σ (fun j => if o.label (v j) i = source s then 1 else 0)).trans_lt h
  rw [map_smul, o.word_killed D s i _ _ hn, smul_zero]

private def replaceLetter (a b : Fin m) (σ : Perm (Fin m)) (j : Fin m) :=
  if σ j = a then v b else v (σ j)

private def expPair (s : Half) (a b : Fin m) (σ : Perm (Fin m)) : ℤ :=
  match s with
  | .pos => if σ.symm a < σ.symm b then 1 else 0
  | .neg => if σ.symm b < σ.symm a then 1 else 0

private theorem pair_action (s : Half) (i : ι) (a b : Fin m)
    (ha : o.label (v a) i = source s) (hb : o.label (v b) i = -source s)
    (hr : o.reflect i (v a) = v b)
    (hz : ∀ j, j ≠ a → j ≠ b → o.label (v j) i = 0) (σ : Perm (Fin m)) :
    (T).obj.ρ (dp D s i 1) (o.word D (v ∘ σ)) =
      weight (D.param i) (expPair s a b σ) • o.word D (replaceLetter v a b σ) := by
  have he : o.slotExp D s i (v ∘ σ) (σ.symm a) = expPair s a b σ := by
    rw [slotExp, Finset.sum_eq_single_of_mem (σ.symm b) (Finset.mem_univ _)]
    · cases s <;> simp [expPair, leftExp, rightExp, hb, source]
      omega
    · intro j _ hj
      by_cases h : j = σ.symm a
      · simp [h]
      have e := hz (σ j) (mt σ.eq_symm_apply.mpr h) (mt σ.eq_symm_apply.mpr hj)
      cases s <;> simp [e, leftExp, rightExp]
  rw [← he]
  refine o.step_word D s i _ _ (σ.symm a) (by simpa using ha) ?_ ?_
  · simp [replaceLetter, hr]
  intro j hj
  have h : σ j ≠ a := mt σ.eq_symm_apply.mpr hj
  refine ⟨?_,by simp [replaceLetter, h]⟩
  by_cases g : σ j = b
  · rw [Function.comp_apply, g, hb]
    cases s <;> decide
  rw [Function.comp_apply, hz (σ j) h g]
  cases s <;> decide

/-- A pair of consecutive letters joined by a simple arrow is invariant
for the corresponding rank-one quantum group. -/
theorem wedge_pair (i : ι) (hi : D.param i = D.q) (a b : Fin m) (hab : a.val + 1 = b.val)
    (ha : o.label (v a) i = 1) (hb : o.label (v b) i = -1)
    (hr : o.reflect i (v a) = v b)
    (hz : ∀ j, j ≠ a → j ≠ b → o.label (v j) i = 0) (s : Half) :
    (T).obj.ρ (dp D s i 1) (o.wedge D v) = 0 := by
  rw [wedge, map_sum]
  simp only [map_smul]
  apply alternating_zero _ _ hab
  intro σ hs
  have inv : o.reflect i (v b) = v a := by rw [← hr, o.reflect_twice D]
  have rep (x y : Fin m) :
      replaceLetter v x y (σ.trans (swap x y)) = replaceLetter v x y σ := by
    funext j
    simp only [replaceLetter, Equiv.trans_apply, swap_apply_def]
    split_ifs <;> grind
  have cancel (u : (T).obj.V) :
      weight (D.param i) 0 • u + (-(D.q : k)⁻¹) • (weight (D.param i) 1 • u) = 0 := by
    rw [hi, weight_zero, one_smul, smul_smul, weight, zpow_one, neg_mul,
      inv_mul_cancel₀ D.q.ne_zero, neg_one_smul, add_neg_cancel]
  cases s with
  | pos =>
    have act := o.pair_action D v .pos i b a hb (by simpa [source] using ha) inv
      (fun j x y => hz j y x)
    rw [act, act, swap_comm a b, rep]
    simpa [expPair, hs, not_lt_of_ge hs.le] using cancel (o.word D (replaceLetter v b a σ))
  | neg =>
    have act := o.pair_action D v .neg i a b ha hb hr hz
    rw [act, act, rep]
    simpa [expPair, hs, not_lt_of_ge hs.le] using cancel (o.word D (replaceLetter v a b σ))

end CatLib.QuantumGroup.MinusculeOrbit
