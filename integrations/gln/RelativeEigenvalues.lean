/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:44:56 +08:00
-/
import integrations.gln.RelativeFormula

/-! # Recovering the two multisets of relative eigenvalues -/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open GenericPurity
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 45000
open PushforwardCocycleRestriction PushforwardTraceFormula
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
variable {V k : Type} [Field k] [Finite k] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
local notation "E₀" => PadicAlgCl ℓ
local notation "I₀" => Fin (finrank ℂ V)

open FibrationGenerators
variable [Algebra k A] [Algebra k B] [IsScalarTower k A B]
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
local notation "k₀" => AlgebraicClosure k

variable {σ : Representation ℂ (FractionFieldGaloisGroup A) V} {τ : Representation ℂ (FractionFieldGaloisGroup A) W}
    (c : PlaceContinuous κ.toRingHom σ) (d : PlaceContinuous κ.toRingHom τ)

include c in
theorem roots_of_trace (X : LadicGaloisSystem ℓ A) (g : Γ₀)
    (h : ∀ m : ℕ, 1 ≤ m → (M X (g^m)⁻¹).trace = κ (character σ (g^m))) :
    rt X g⁻¹ = (σ g).charpoly.roots.map κ := by
  rw [← row_roots c]
  apply ps_inj (zero_notMem_system_eigenvalues _ _) (zero_notMem_system_eigenvalues _ _) 1
  intro m hm
  rw [powerSum_eigenvalues_eq_trace_pow,powerSum_eigenvalues_eq_trace_pow,
    inv_pow,row_trace c,h m hm]

include c in
theorem twisted_roots (X : LadicGaloisSystem ℓ A) (g : Γ₀) {q : E₀} (nq : q ≠ 0)
    (h : ∀ m : ℕ, 1 ≤ m → (M X (g^m)⁻¹).trace = q^m * κ (character σ (g^m))) :
    rt X g⁻¹ = ((σ g).charpoly.roots.map κ).map (q * ·) := by
  rw [← row_roots c]
  apply ps_inj (zero_notMem_system_eigenvalues _ _) _ 1
  · intro m hm
    rw [ps_smul,powerSum_eigenvalues_eq_trace_pow,powerSum_eigenvalues_eq_trace_pow,
      inv_pow,row_trace c,h m hm]
  · intro e
    obtain ⟨x,m,z⟩ := Multiset.mem_map.mp e
    exact mul_ne_zero nq (show x ≠ 0 from fun f =>
      zero_notMem_system_eigenvalues (rows c) g⁻¹ (f ▸ m)) z

variable {P : Projection A B} {b : B} {a : A} {X : LadicGaloisSystem ℓ B}

omit [Finite k] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [IsScalarTower k A B] in
theorem Formula.weighted_trace (F : Formula k b X a σ τ κ)
    (h : PushforwardHypotheses k k₀ b X P.e)
    (p : PushforwardCoinvariantData k k₀ b X P.e P.q)
    (same : ∀ g, (M p.R0 g⁻¹).trace = κ (character σ g))
    {n : ℕ} (hn : 1 ≤ n) {u : A →ₐ[k] k₀} (hu : u a ≠ 0)
    (hu' : u p.a ≠ 0) {g : Γ₀} (hg : Frb u n g) :
    (M p.R1 g⁻¹).trace = (Nat.card k : E₀)^n * κ (character τ g) := by
  have z := p.tr n hn u ⟨hu',rat_of_frb hg⟩
  rw [F n hn u hu g hg,tr_eq pts_holds h.1 p.nice p.u0 hu' hg,
    tr_eq pts_holds h.1 p.nice p.u1 hu' hg,same,map_sub,mul_sub,sub_right_inj] at z
  exact z.symm

omit [Finite k] [FiniteDimensional ℂ V] [IsScalarTower k A B] in
include d in
theorem Formula.low (F : Formula k b X a σ τ κ)
    (h : PushforwardHypotheses k k₀ b X P.e)
    (p : PushforwardCoinvariantData k k₀ b X P.e P.q)
    (same : ∀ g, (M p.R0 g⁻¹).trace = κ (character σ g))
    {n : ℕ} (hn : 1 ≤ n) {u : A →ₐ[k] k₀} (hu : u a ≠ 0)
    (hu' : u p.a ≠ 0) {g : Γ₀} (hg : Frb u n g)
    (bound : ∀ x ∈ p.R1.ev n u, ‖κ.symm x‖ < (Nat.card k : ℝ)^n) :
    ∀ x ∈ (τ g).charpoly.roots, ‖x‖ < 1 := by
  have := h.1.1
  have nq : 0 < Nat.card k := Nat.card_pos
  have e := twisted_roots d p.R1 g (q := (Nat.card k : E₀)^n)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr nq.ne'))
    fun m hm => by
      rw [← pow_mul]
      exact F.weighted_trace h p same (Nat.mul_pos hn hm) hu hu' (isFrobenius_pow₂ hg m)
  rw [ev_eq pts_holds h.1 p.nice p.u1 hu' hg,e] at bound
  intro x hx
  have z := bound _ (Multiset.mem_map_of_mem (f := ((Nat.card k : E₀)^n * ·))
    (Multiset.mem_map_of_mem (f := κ) hx))
  rw [map_mul,map_pow,map_natCast,κ.symm_apply_apply,norm_mul,norm_pow,
    Complex.norm_natCast] at z
  exact lt_of_mul_lt_mul_left (z.trans_eq (mul_one _).symm) (by positivity)

end Relative
end CatLib.Frobenius.Gln
