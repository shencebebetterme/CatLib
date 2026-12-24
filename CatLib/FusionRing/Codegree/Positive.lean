/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:11:28 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Extension
public import Mathlib.Analysis.Complex.Order

/-! # Positivity of formal codegrees

A simple module's central block has strictly positive trace. This
gives positivity of the formal codegree without assuming the matrices
of the representation are unitary. See Etingof, Nikshych and Ostrik, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module
open scoped TensorProduct ComplexOrder
set_option backward.isDefEq.respectTransparency false

variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : A →+* End ℂ V)

theorem formal_positive
    (irr : ∀ U : Submodule ℂ V, (∀ i v, v ∈ U → ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤) :
    0 < formal B ρ := by
  let := B.integralStar
  let := BasedRingData.complexStarModule (A := A)
  let := Module.Finite.of_basis (B.basis.baseChange ℂ)
  obtain ⟨nz,p,hp,tr,_⟩ := support B ρ irr
  obtain ⟨r,pr,e⟩ := B.complexTrace_positive.positive_of_idempotent hp.idem hp.ne
  rw [tr] at e
  have h := (div_eq_iff nz).mp e
  have u : formal B ρ = (((finrank ℂ V : ℝ) / r : ℝ) : ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_natCast,h,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr pr.ne')]
  rw [u]
  exact Complex.zero_lt_real.mpr (div_pos (Nat.cast_pos.mpr finrank_pos) pr)

end CatLib.Codegree
