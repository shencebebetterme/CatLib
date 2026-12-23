/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:11:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootGenerators

/-! # Uniqueness of a lowest weight matrix coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k ι : Type*} [Field k] {D : Datum k ι} (χ : ι → kˣ)

/-- The boundary equations determine the matrix coefficient on all words.
Only the toral and mixed relations enter the straightening. -/
theorem lowest_coefficient_zero (f : U D →ₗ[k] k)
    (one : f 1 = 0) (raise : ∀ i x, f (E D i * x) = 0)
    (lower : ∀ i x, f (x * F D i) = 0)
    (weight : ∀ i x, f (x * K D i) = f x * χ i) (x : U D) : f x = 0 := by
  let S := Submonoid.closure (Set.range (E D))
  let P (y : U D) := ∀ w ∈ S, f (y*w) = 0
  have inv (i : ι) (a : U D) : f (a * Kinv D i) = 0 ↔ f a = 0 := by
    have q := weight i (a * Kinv D i)
    rw [mul_assoc,Kinv_mul_K,mul_one] at q
    exact (mul_eq_zero_iff_right (Units.ne_zero (χ i))).symm.trans (by rw [← q])
  have tor (i : ι) {y : U D} (hy : P y) : P (y*K D i) ∧ P (y*Kinv D i) := by
    have aux (w : U D) (hw : w ∈ S) :
        f (y*K D i*w) = 0 ∧ f (y*Kinv D i*w) = 0 := by
      induction hw using Submonoid.closure_induction_left generalizing y with
      | one =>
        have e := hy 1 S.one_mem
        rw [mul_one] at e
        simp [weight,inv,e]
      | mul_left z hz w hw ih =>
        obtain ⟨j,rfl⟩ := hz
        have p : P (y*E D j) := by
          intro t ht
          rw [mul_assoc]
          exact hy _ (S.mul_mem (Submonoid.subset_closure ⟨j,rfl⟩) ht)
        obtain ⟨a,b⟩ := ih p
        rw [← mul_assoc,mul_assoc y (K D i),K_mul_E,
          mul_smul_comm,← mul_assoc,smul_mul_assoc,map_smul,a,smul_zero,
          ← mul_assoc,mul_assoc y (Kinv D i),Kinv_mul_E,
          mul_smul_comm,← mul_assoc,smul_mul_assoc,map_smul,b,smul_zero]
        exact ⟨rfl,rfl⟩
    exact ⟨fun w hw => (aux w hw).1,fun w hw => (aux w hw).2⟩
  have stable (y : U D) (hy : P y) (a : Generator ι) : P (y * gen D a) := by
    cases a with
    | K i => exact (tor i hy).1
    | Kinv i => exact (tor i hy).2
    | E i =>
      intro w hw
      rw [mul_assoc]
      exact hy _ (S.mul_mem (Submonoid.subset_closure ⟨i,rfl⟩) hw)
    | F i =>
      intro w hw
      change f (y * F D i * w) = 0
      induction hw using Submonoid.closure_induction_left generalizing y with
      | one => rw [mul_one,lower]
      | mul_left z hz w hw ih =>
        obtain ⟨j,rfl⟩ := hz
        have p : P (y*E D j) := by
          intro t ht
          rw [mul_assoc]
          exact hy _ (S.mul_mem (Submonoid.subset_closure ⟨j,rfl⟩) ht)
        rw [← mul_assoc,mul_assoc y (F D i)]
        by_cases eq : j = i
        · subst j
          have e : F D i * E D i = E D i * F D i - D.coeff i • (K D i-Kinv D i) := by
            rw [← commutator,sub_sub_cancel]
          rw [e,mul_sub,← mul_assoc,mul_smul_comm,mul_sub,sub_mul,smul_mul_assoc,
            sub_mul,map_sub,map_smul,map_sub,ih _ p,(tor i hy).1 w hw,(tor i hy).2 w hw]
          simp
        rw [← E_mul_F D eq,← mul_assoc]
        exact ih _ p
  have hx : x ∈ (Algebra.adjoin k (Set.range (gen D))).toSubmodule := by
    rw [adjoin_range_gen]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul _ _ _ a => rw [map_smul,a,smul_zero]
  | mem z hz =>
    suffices P z by simpa using this 1 S.one_mem
    induction hz using Submonoid.closure_induction_right with
    | one =>
      intro w hw
      rw [one_mul]
      induction hw using Submonoid.closure_induction_left with
      | one => exact one
      | mul_left a ha _ _ _ => obtain ⟨i,rfl⟩ := ha; exact raise i _
    | mul_right y _ w hw ih =>
      obtain ⟨i,rfl⟩ := hw
      exact stable y ih i

theorem lowest_coefficient_ext {f g : U D →ₗ[k] k}
    (one : f 1 = g 1)
    (raise : ∀ i x, f (E D i * x) = 0) (raise' : ∀ i x, g (E D i * x) = 0)
    (lower : ∀ i x, f (x * F D i) = 0) (lower' : ∀ i x, g (x * F D i) = 0)
    (weight : ∀ i x, f (x * K D i) = f x * χ i)
    (weight' : ∀ i x, g (x * K D i) = g x * χ i) : f = g := by
  ext x
  exact sub_eq_zero.mp (lowest_coefficient_zero χ (f-g) (by simp [one])
    (fun i y => by simp [raise,raise']) (fun i y => by simp [lower,lower'])
    (fun i y => by simp [weight,weight',sub_mul]) x)

end CatLib.QuantumGroup
