/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:31:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameLayers

/-! # Faithfulness on normalized charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K] {F L : IntermediateField k K}
    {D : Subring K} [Algebra.IsAlgebraic F K]

theorem Normal.multiply (h : Normal D F) (x : K) :
    ∃ d ∈ D, d ≠ 0 ∧ IsIntegral D (d * x) := by
  let _ := h.embed.toAlgebra
  have := h.fractionRing
  have : IsScalarTower D F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgebraic D x := (IsFractionRing.isAlgebraic_iff D F K).mpr
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  obtain ⟨d,ne,m⟩ := this.exists_integral_multiple
  exact ⟨d,d.2,fun z => ne (Subtype.ext z),m⟩

theorem Normal.test (h : Normal D F) (le : F ≤ L) (g : RingAut K)
    (fix : ∀ z ∈ normRing D L, g z = z) : ∀ z ∈ L, g z = z := by
  intro z m
  obtain ⟨d,u,ne,a⟩ := h.multiply z
  have l : d ∈ L := le (h.le u)
  have t := fix (d*z) ⟨L.mul_mem l m,a⟩
  rw [map_mul,fix d ⟨l,integral_mem u⟩] at t
  exact mul_left_cancel₀ ne t

theorem Normal.separates (h : Normal D F) (le : F ≤ L)
    (s : Stable (action F) (normRing D L)) (g : Gal(K/F)) :
    s.action g = 1 ↔ ∀ z ∈ L, g z = z := by
  rw [← map_one s.action,s.eq_iff,map_one]
  exact ⟨fun a => h.test le _ a,fun a z m => a z m.1⟩

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
