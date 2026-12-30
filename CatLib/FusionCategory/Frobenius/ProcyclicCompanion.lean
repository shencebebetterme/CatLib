/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:09:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurvePlaces

/-! # The companion over a finite field

The Frobenius conjugacy class of a point is a unit at the target
prime. Bound the traces of all integral powers and extend the
semisimplification from the integers to the profinite integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Multiplicative

variable {H K V : Type} [Group H] [NormedField K] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {κ : ℂ →+* K} {ρ : Representation ℂ H V} {g : H}

theorem UnitsAt.inv (u : UnitsAt κ ρ g) : UnitsAt κ ρ g⁻¹ := by
  intro a ha
  rw [Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.mem_spectrum_iff_isRoot_charpoly] at ha
  have e : a⁻¹ ∈ spectrum ℂ (ρ g) := by
    change a ∈ spectrum ℂ (ρ.toHomUnits g⁻¹).val at ha
    rw [map_inv,← spectrum.map_inv] at ha
    exact ha
  rw [End.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at e
  have n := u _ e
  rwa [map_inv₀,norm_inv,inv_eq_one] at n

theorem UnitsAt.pow (u : UnitsAt κ ρ g) {n : ℕ} (hn : 0 < n) :
    UnitsAt κ ρ (g ^ n) := by
  intro z hz
  rw [map_pow,Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← End.mem_spectrum_iff_isRoot_charpoly,spectrum.map_pow_of_pos _ hn] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  rw [End.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero] at ha
  rw [map_pow,norm_pow,u _ ha,one_pow]

theorem UnitsAt.trace_le [IsUltrametricDist K] (u : UnitsAt κ ρ g) :
    ‖κ (character ρ g)‖ ≤ 1 := by
  unfold character
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (ρ g).charpoly)]
  suffices ∀ s : Multiset ℂ, (∀ a ∈ s, ‖κ a‖ = 1) → ‖κ s.sum‖ ≤ 1 from this _ u
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    intro h
    rw [Multiset.sum_cons,map_add]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    exact max_le (h x (Multiset.mem_cons_self _ _)).le
      (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℂ ≃+* PadicAlgCl ℓ}

/-- A single unit test suffices to realize all the integral powers
by a continuous representation of the procyclic group. -/
theorem UnitsAt.procyclic (u : UnitsAt ι.toRingHom ρ g) :
    ∃ τ : Representation ℂ ProInt V, PlaceContinuous ι.toRingHom τ ∧
      ∀ n : ℤ, character τ (frobenius ^ n) = character ρ (g ^ n) := by
  let M := pull ρ (zpowersHom _ g)
  obtain ⟨η,ss,_,eq⟩ := linear_semisimplification M
  have bound : PlaceBounded ι.toRingHom η := by
    apply bounded_of_trace
    refine ⟨max 1 ‖ι.toRingHom (character ρ 1)‖,fun k => ?_⟩
    rw [show character η k = character ρ (g ^ k.toAdd) from eq k]
    cases k.toAdd with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast,zpow_natCast]
      cases n with
      | zero => rw [pow_zero]; exact le_max_right _ _
      | succ n => exact (u.pow n.succ_pos).trace_le.trans (le_max_left _ _)
    | negSucc n =>
      rw [zpow_negSucc,← inv_pow]
      exact (u.inv.pow n.succ_pos).trace_le.trans (le_max_left _ _)
  obtain ⟨τ,c,e⟩ := extend_bounded ι η bound
  refine ⟨τ,c,fun n => ?_⟩
  rw [show frobenius ^ n = incl _ (ofAdd n) from frobenius_zpow (ofAdd n)]
  exact (congrArg (LinearMap.trace ℂ V) (DFunLike.congr_fun e (ofAdd n))).trans (eq _)

end CatLib.Frobenius.External.Companion
