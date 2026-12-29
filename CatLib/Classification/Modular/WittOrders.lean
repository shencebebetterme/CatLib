/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:12 +08:00
-/
module

public import CatLib.Classification.Modular.WittCoordinates

/-! # Complete generator expressions and finite orders in small ranks

Every generator expression is realized. This follows from the independent
count by anisotropic classes and the reduction to the seventy expressions.
There are twenty-two torsion classes and forty-eight of infinite order.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankModular
open CategoryTheory Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem FreeLabel.ne_zero (i : FreeLabel) : i.value ≠ 0 := by
  intro e
  have t : GeneratorLabel.value (.inr (.inl i)) = GeneratorLabel.value (.inl (.inl 0)) :=
    e.trans (by simp [GeneratorLabel.value])
  exact Sum.inl_ne_inr (GeneratorLabel.value_injective t).symm

theorem FreeLabel.not_finite (i : FreeLabel) : i.value ∉ finitePart :=
  fun h => i.ne_zero (AddSubgroup.disjoint_def.mp free_disjoint_finite i.mem h)

theorem FibLetter.not_finite (i : FibLetter) : i.value ∉ finitePart :=
  FreeLabel.not_finite (.inl (.inl ⟨0,pairs i.1⟩,i.2))

theorem GeneratorLabel.finite_iff (i : GeneratorLabel) :
    IsOfFinAddOrder i.value ↔ ∃ a, i = Sum.inl a := by
  rw [torsion_iff i.mem_wittSubgroup]
  refine ⟨?_,by rintro ⟨a,rfl⟩;exact FiniteLabel.mem a⟩
  rcases i with a|(b|⟨c,d⟩)
  · exact fun _ => ⟨a,rfl⟩
  · exact fun h => (b.not_finite h).elim
  intro h
  have u := FiniteLabel.mem (.inr (.inl d))
  rw [FiniteLabel.semion] at u
  have e := finitePart.sub_mem h u
  rw [value,add_sub_cancel_right] at e
  exact (c.not_finite e).elim

theorem finite_iff {x : WittGroup ℂ} (h : ∃ i : WittLabel, i.value = x) :
    IsOfFinAddOrder x ↔ ∃ a : FiniteLabel, a.value = x := by
  obtain ⟨i,rfl⟩ := h
  rw [← generatorEquiv_value i,GeneratorLabel.finite_iff]
  constructor
  · rintro ⟨a,e⟩
    exact ⟨a,by rw [e];rfl⟩
  rintro ⟨a,e⟩
  exact ⟨a,GeneratorLabel.value_injective e.symm⟩

/-- Record exactly the finite-order classes that occur among the
seventy low-rank classes. -/
def finiteEquiv : {i : WittLabel // IsOfFinAddOrder i.value} ≃ FiniteLabel := by
  let g (a : FiniteLabel) := generatorEquiv.symm (.inl a)
  have h (a : FiniteLabel) : IsOfFinAddOrder (g a).value := by
    rw [← generatorEquiv_value,GeneratorLabel.finite_iff]
    exact ⟨a,generatorEquiv.apply_symm_apply _⟩
  refine (Equiv.ofBijective (fun a => (⟨g a,h a⟩ : {i : WittLabel // IsOfFinAddOrder i.value}))
    ⟨?_,?_⟩).symm
  · intro a b e
    exact Sum.inl.inj (generatorEquiv.symm.injective (congrArg Subtype.val e))
  intro i
  have e := i.property
  rw [← generatorEquiv_value,GeneratorLabel.finite_iff] at e
  obtain ⟨a,t⟩ := e
  exact ⟨a,Subtype.ext (generatorEquiv.symm_apply_eq.mpr t.symm)⟩

theorem order_counts :
    Nat.card {i : WittLabel // IsOfFinAddOrder i.value} = 22 ∧
    Nat.card {i : WittLabel // ¬ IsOfFinAddOrder i.value} = 48 := by
  let := wittLabel_finite
  have t := (Nat.card_congr finiteEquiv).trans FiniteLabel.card
  have e := Nat.card_congr (Equiv.sumCompl (fun i : WittLabel => IsOfFinAddOrder i.value))
  rw [Nat.card_sum,t,WittLabel.card] at e
  exact ⟨t,by omega⟩

namespace FiniteLabel
open WZW.Generation Signature.Pointed
local notation "p₃" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "p₅" => (Subtype.mk 5 (by decide) : Nat.Primes)

def order : FiniteLabel → ℕ
  | .inl i => 16 / Nat.gcd 16 i.val
  | .inr (.inl _) => 8
  | .inr (.inr (.inl _)) => 4
  | .inr (.inr (.inr _)) => 2

theorem order_eq (i : FiniteLabel) : addOrderOf i.value = i.order := by
  rcases i with a|(b|b|b)
  · rw [ising,SuperWitt.isingEquiv_val,order]
    by_cases z : a.val = 0
    · rw [z,zero_smul,addOrderOf_zero]
      decide
    rw [addOrderOf_nsmul' _ z,Fermionic.ising_order]
  · rw [semion,order]
    cases b
    · exact semion_order
    exact (addOrderOf_neg _).trans semion_order
  · rw [three,order]
    cases b <;> simp [oriented,primeLine_order_three p₃ (by decide)]
  rw [order,addOrderOf_eq_prime_iff]
  constructor
  · rw [five,smul_add,primeLine_double_one p₅ (by decide)]
    have h := (addOrderOf_eq_prime_iff.mp (primary_order p₅)).1
    split <;> simp [h]
  intro e
  have t : GeneratorLabel.value (.inl (.inr (.inr (.inr b)))) =
      GeneratorLabel.value (.inl (.inl 0)) :=
    e.trans (by simp [GeneratorLabel.value])
  exact Sum.inl_ne_inr (Sum.inl.inj (GeneratorLabel.value_injective t)).symm

end FiniteLabel

theorem GeneratorLabel.order_eq (i : GeneratorLabel) :
    addOrderOf i.value = Sum.elim FiniteLabel.order (fun _ => 0) i := by
  rcases i with a|b
  · exact FiniteLabel.order_eq a
  apply addOrderOf_eq_zero_iff.mpr
  rw [GeneratorLabel.finite_iff]
  rintro ⟨a,h⟩
  cases h

/-- Positive orders are counted directly on the finite list. -/
theorem order_count (n : ℕ) (hn : n ≠ 0) :
    Nat.card {i : WittLabel // addOrderOf i.value = n} =
      Nat.card {a : FiniteLabel // a.order = n} := by
  let g (a : FiniteLabel) := generatorEquiv.symm (.inl a)
  have val (a : FiniteLabel) : addOrderOf (g a).value = a.order := by
    unfold g
    rw [← generatorEquiv_value,Equiv.apply_symm_apply,GeneratorLabel.order_eq]
    rfl
  let f (a : {a : FiniteLabel // a.order = n}) : {i : WittLabel // addOrderOf i.value = n} :=
    ⟨g a.val,(val a.val).trans a.property⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · intro a b h
    exact Subtype.ext (Sum.inl.inj (generatorEquiv.symm.injective (congrArg Subtype.val h)))
  intro i
  have h := i.property
  rw [← generatorEquiv_value,GeneratorLabel.order_eq] at h
  rcases e : generatorEquiv i.val with a|b
  · rw [e] at h
    exact ⟨⟨a,h⟩,Subtype.ext (generatorEquiv.symm_apply_eq.mpr e.symm)⟩
  rw [e] at h
  exact (hn h.symm).elim

theorem exact_orders :
    Nat.card {i : WittLabel // addOrderOf i.value = 1} = 1 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 2} = 3 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 4} = 4 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 8} = 6 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 16} = 8 ∧
    Nat.card {i : WittLabel // addOrderOf i.value = 0} = 48 := by
  rw [order_count 1 (by decide),order_count 2 (by decide),order_count 4 (by decide),
    order_count 8 (by decide),order_count 16 (by decide)]
  simp only [addOrderOf_eq_zero_iff,order_counts.2,and_true,Nat.card_eq_fintype_card]
  decide +kernel

end CatLib.LowRankModular
