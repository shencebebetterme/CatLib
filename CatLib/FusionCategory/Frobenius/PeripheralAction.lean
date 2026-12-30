/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:03:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SphereDuality

/-! # Frobenius and the subspace cut out by peripheral powers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
    {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q r : ℕ} {a : A}

namespace adicCocycles

variable {α : Representation ℂ B V} (z : adicCocycles κ α)

omit [CompactSpace B] in
theorem eval_pow_fixed {x : B} (h : α x = 1) (n : ℕ) :
    eval (x ^ n) z = (n : ℂ) • eval x z := by
  induction n with
  | zero => rw [pow_zero,eval_one,Nat.cast_zero,zero_smul]
  | succ n ih =>
    rw [pow_succ',law,h,End.one_apply,ih,Nat.cast_succ,add_smul,one_smul]

omit [CompactSpace B] in
theorem eval_conjugate_fixed {x : B} (h : α x = 1) (b : B) :
    eval (b * x * b⁻¹) z = α b (eval x z) := by
  have e := law z b b⁻¹
  rw [mul_inv_cancel,eval_one] at e
  rw [law,law,map_mul,h,mul_one,add_left_comm,← e,add_zero]

omit [CompactSpace B] in
theorem eval_power_conjugate {x : B} (h : α (x ^ r) = 1) (b : B) (q : ℕ) :
    eval ((b*x^q*b⁻¹)^r) z = (q : ℂ) • α b (eval (x^r) z) := by
  have u : α ((x^r)^q) = 1 := by rw [map_pow,h,one_pow]
  rw [conj_pow,← pow_mul,mul_comm q,pow_mul,eval_conjugate_fixed z u,eval_pow_fixed z h,
    map_smul]

end adicCocycles

namespace NormalInclusion

variable (N : NormalInclusion j)
local notation "α" => pull ρ j
local notation "T" => CoefficientAction.z1 κ (N.coefficients ρ)

/-- The lift acts on each meridian by the q-th power up to
geometric conjugacy. -/
def Peripheral (a : A) (D : Set B) (q : ℕ) : Prop :=
  ∀ x ∈ D, ∃ b, N.action a x = b * x^q * b⁻¹

omit [CompactSpace B] [T2Space A] [IsTopologicalGroup A] in
theorem Peripheral.powers (h : N.Peripheral a D q) {x : B} (m : x ∈ D) (r : ℕ) :
    ∃ b, N.action a (x^r) = b * (x^r)^q * b⁻¹ := by
  obtain ⟨b,hb⟩ := h x m
  exact ⟨b,by rw [map_pow,hb,conj_pow,← pow_mul,mul_comm q,pow_mul]⟩

theorem inverse_action (z : adicCocycles κ α) (a : A) (x : B) :
    eval x (T a⁻¹ z) = ρ a⁻¹ (eval (N.action a x) z) := by
  rw [CoefficientAction.z1_apply,inv_inv]
  rfl

theorem power_action (h : N.Peripheral a D q)
    (triv : ∀ x ∈ D, α (x ^ r) = 1) {z : adicCocycles κ α} (loc : KillsPowers D r z) :
    KillsPowers D r (T a⁻¹ z) := by
  intro x m
  obtain ⟨b,hb⟩ := h x m
  rw [N.inverse_action,map_pow,hb,eval_power_conjugate z (triv x m),loc x m,
    map_zero,smul_zero,map_zero]

end NormalInclusion

omit [CompactSpace B] in
def parabolicClasses (κ : ℂ →+* K) (α : Representation ℂ B V)
    (D : Set B) (r : ℕ) : Submodule ℂ (adicH1 κ α) where
  carrier := {x | ∃ z, KillsPowers D r z ∧ mkClass κ α z = x}
  zero_mem' := ⟨0,fun _ _ => map_zero _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨x+y,fun g m => by rw [map_add,h g m,k g m,add_zero],map_add _ _ _⟩
  smul_mem' := by
    rintro b _ ⟨x,h,rfl⟩
    exact ⟨b • x,fun g m => by rw [map_smul,h g m,smul_zero],map_smul _ _ _⟩

end CatLib.Frobenius.External.Companion
