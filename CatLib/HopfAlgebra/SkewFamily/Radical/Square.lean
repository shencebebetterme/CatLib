/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1537, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.SkewFamily.FirstLayer
public import CatLib.HopfAlgebra.DualHopfAlgebra
public import CatLib.HopfAlgebra.Dual.Properties
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
/-! # The radical and its square in the dual of a pointed coalgebra

Restriction to the group-likes detects the radical. By Taft–Wilson its
square is detected by restriction to the first coradical layer.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace CatLib.HopfCohomology.Pointed

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The linear forms that vanish on every group-like element. -/
def vanishing : Submodule k (Dual k C) where
  carrier := {φ | ∀ g : C, IsGroupLikeElem k g → φ g = 0}
  zero_mem' _ _ := rfl
  add_mem' hφ hψ g hg := by simp [hφ g hg, hψ g hg]
  smul_mem' c φ hφ g hg := by simp [hφ g hg]

variable {k C}

/-- Convolution at a group-like element, in the dual algebra. -/
theorem dual_mul_apply_groupLike (φ ψ : Dual k C) {g : C} (hg : IsGroupLikeElem k g) :
    (φ * ψ) g = φ g * ψ g :=
  convMul_apply_groupLike φ ψ hg.comul_eq_tmul_self

/-- The functionals vanishing on the group-like elements form a right ideal. -/
theorem mul_mem_vanishing_right {φ : Dual k C} (hφ : φ ∈ vanishing k C) (ψ : Dual k C) :
    φ * ψ ∈ vanishing k C :=
  fun g hg => by rw [dual_mul_apply_groupLike _ _ hg, hφ g hg, zero_mul]

/-- The functionals vanishing on the group-like elements form a left ideal. -/
theorem mul_mem_vanishing_left {φ : Dual k C} (hφ : φ ∈ vanishing k C) (ψ : Dual k C) :
    ψ * φ ∈ vanishing k C :=
  fun g hg => by rw [dual_mul_apply_groupLike _ _ hg, hφ g hg, mul_zero]

/-- Nilpotence follows from the radical criterion for the convolution algebra. -/
theorem exists_vanishing_pow_eq_bot [FiniteDimensional k C] (hC : IsPointedCoalgebra k C) :
    ∃ N : ℕ, vanishing k C ^ N = ⊥ := by
  have : IsArtinianRing (Dual k C) := IsArtinianRing.of_finite k (Dual k C)
  obtain ⟨N, hN⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson (Dual k C)))
  refine ⟨N, eq_bot_iff.2 fun x hx => ?_⟩
  suffices ∀ n, ∀ y ∈ vanishing k C ^ n, y ∈ Ring.jacobson (Dual k C) ^ n by
    have := this N x hx
    rwa [hN] at this
  intro n
  induction n with
  | zero => intro y _; simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    intro y hy
    rw [Submodule.pow_succ] at hy ⊢
    exact Submodule.mul_induction_on hy
      (fun a ha b hb => Ideal.mul_mem_mul (ih a ha) (hC.mem_jacobson_of_vanishes_on_groupLike fun g => hb _ g.isGroupLikeElem_val))
      fun a b ha hb => add_mem ha hb


variable {H Γ ι : Type*} [Ring H] [Bialgebra k H] [FiniteDimensional k H]
    [CommGroup Γ] {F : SkewFamily k H Γ ι}

/-- A linear functional killing all group-likes and translates of the
distinguished skew primitives belongs to the square of the radical. -/
theorem SkewFamily.IsMaximal.mem_vanishing_sq (hF : F.IsMaximal) (hp : IsPointedCoalgebra k H)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) {φ : Dual k H}
    (h0 : ∀ a, φ (F.group a) = 0) (h1 : ∀ a i, φ (F.group a * F.x i) = 0) :
    φ ∈ vanishing k H ^ 2 := by
  set P := (vanishing k H ^ 2).map (Hopf.Dual.linearEquiv k H).toLinearMap with hP
  have hle : P.dualCoannihilator ≤ coalgebraCoradicalFiltration k H 1 := by
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    rw [mem_coalgebraCoradicalFiltration, show 1 + 1 = (2 : ℕ) from rfl, Submodule.pow_succ, Submodule.pow_one]
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have ha' : (show Dual k H from a) ∈ vanishing k H :=
        fun g hg => eval_groupLike_of_mem_jacobson ⟨g, hg⟩ ha
      have hb' : (show Dual k H from b) ∈ vanishing k H :=
        fun g hg => eval_groupLike_of_mem_jacobson ⟨g, hg⟩ hb
      exact hx _ ⟨_, by rw [pow_two]; exact Submodule.mul_mem_mul ha' hb', rfl⟩
    · intro a b ha hb
      change a.ofConv x + b.ofConv x = 0
      rw [ha, hb, add_zero]
  rw [← hF.span_firstFamily hp (fun g => hG _ g.isGroupLikeElem_val)] at hle
  have hk : Submodule.span k (Set.range F.firstFamily) ≤ LinearMap.ker φ.ofConv := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a | ⟨a, i⟩, rfl⟩
    · exact h0 a
    · exact h1 a i
  have h : Hopf.Dual.linearEquiv k H φ ∈ P.dualCoannihilator.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun x hx => hk (hle hx)
  rw [Subspace.dualCoannihilator_dualAnnihilator_eq, hP, Submodule.mem_map] at h
  obtain ⟨ψ, hψ, e⟩ := h
  rwa [(Hopf.Dual.linearEquiv k H).injective e] at hψ

end CatLib.HopfCohomology.Pointed
