/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:55:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Configuration
public import Mathlib.LinearAlgebra.Trace

/-! # Rigidity of the trace-free local system -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)

theorem trace_conjugate (g : G) (x : End ℂ V) :
    LinearMap.trace ℂ V (ρ.linHom ρ g x) = LinearMap.trace ℂ V x := by
  change LinearMap.trace ℂ V (ρ g * (x * ρ g⁻¹)) = _
  rw [LinearMap.trace_mul_comm,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

def traceZero : Subrepresentation (ρ.linHom ρ) where
  toSubmodule := LinearMap.ker (LinearMap.trace ℂ V)
  apply_mem_toSubmodule := fun g x hx => (trace_conjugate ρ g x).trans hx

variable [FiniteDimensional ℂ V]

/-- Subtracting the normalized trace times the identity commutes with
conjugation, so it also projects a global primitive to a trace-free one. -/
theorem parabolic_traceZero {S : Set G} (h : Parabolic S (Rep.of (ρ.linHom ρ))) :
    Parabolic S (Rep.of (traceZero ρ).toRepresentation) := by
  let t := LinearMap.trace ℂ V
  let d : ℂ := finrank ℂ V
  let p : End ℂ V →ₗ[ℂ] End ℂ V :=
    LinearMap.id - t.smulRight (d⁻¹ • (1 : End ℂ V))
  have mem (x : End ℂ V) : p x ∈ (traceZero ρ).toSubmodule := by
    change t (x - t x • d⁻¹ • (1 : End ℂ V)) = 0
    rcases subsingleton_or_nontrivial V with hz | hn
    · rw [Subsingleton.elim (x - _) 0, map_zero]
    have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne'
    rw [map_sub,map_smul,map_smul,show t 1 = d from LinearMap.trace_one ℂ V,
      smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hd,mul_one,sub_self]
  refine h.retract (traceZero ρ).toSubmodule.subtype (p.codRestrict _ mem)
    (fun _ _ => rfl) ?_ ?_
  · intro g x
    apply Subtype.ext
    change ρ.linHom ρ g x - t (ρ.linHom ρ g x) • d⁻¹ • (1 : End ℂ V) =
      ρ.linHom ρ g (x - t x • d⁻¹ • (1 : End ℂ V))
    have e : ρ.linHom ρ g 1 = 1 := by
      change ρ g * (1 * ρ g⁻¹) = 1
      rw [one_mul,← map_mul,mul_inv_cancel,map_one]
    rw [map_sub,map_smul,map_smul,e,show t (ρ.linHom ρ g x) = t x from trace_conjugate ρ g x]
  · intro x
    apply Subtype.ext
    change x.val - t x.val • d⁻¹ • (1 : End ℂ V) = x.val
    rw [show t x.val = 0 from x.property,zero_smul,sub_zero]

end CatLib.Frobenius.External
