/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:46:04 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.AbelianPentagon

/-! # Common multiples of the times of expansion

Pass to a subsequence to synchronize with a recurrent coefficient
system. Multiplying the time by a positive integer preserves the signs
of the logarithmic priorities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial External.Companion External.Companion.Weights Association
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {r n k m : ℕ} {u : Samples}

theorem positive_multiple (h : u ∈ positive κ) (hm : 0 < m) :
    (fun j => u (m*j)) ∈ positive κ := by
  refine mode_induction (motive := fun v => (fun j => v (m*j)) ∈ positive κ) h
    ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro z l p P
  have q (a : ℕ) : 0 < priority κ (z^(a+1)) := by
    induction a with
    | zero => rwa [pow_one]
    | succ a ih =>
      rw [pow_succ z (a+1), (l.pow _).priority_mul l]
      exact add_pos ih p
  have t : 0 < priority κ (z^m) := by
    obtain _|a := m
    · omega
    exact q a
  have e : (fun j => wave z P (m*j)) = wave (z^m) (P.comp (C (m:ℂ) * X)) := by
    ext1 j
    simp only [wave,Nat.cast_mul,pow_mul,eval_comp,eval_mul,eval_C,eval_X]
  rw [e]
  exact wave_modes (l.pow m) t _

theorem Expanding.multiple (h : Expanding κ u) (hm : 0 < m) :
    Expanding κ (fun j => u (m*j)) := ⟨fun j => h.near (m*j),positive_multiple h.modes hm⟩

theorem Phase.multiple (h : Phase κ u) (hm : 0 < m) :
    Phase κ (fun j => u (m*j)) := by
  obtain ⟨v,p,a⟩ := h.modes
  refine ⟨fun j => h.near (m*j),_,positive_multiple p hm,fun j => ?_⟩
  rw [mul_zero,a]

theorem ExpandsOver.multiple {F : Type} [Group F] [TopologicalSpace F]
    {q : GroupOf r n →ₜ* F} {σ : GroupOf r n →ₜ* GroupOf r n}
    (h : ExpandsOver κ q σ k) (hm : 0 < m) : ExpandsOver κ q σ (k*m) := by
  refine ⟨mul_pos h.pos hm,h.fixed,fun f e g v => ?_,fun f e g => ?_⟩
  · simp_rw [mul_assoc k m]
    exact (h.kernel f e g v).multiple hm
  simp_rw [mul_assoc k m]
  exact (h.shift f e g).multiple hm

end CatLib.Frobenius.Growth.Torus
