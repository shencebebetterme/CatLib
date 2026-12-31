/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:29:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayerExpansion

/-! # Finiteness and clearing denominators on a normalized chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open Arrangement

variable {J k K E : Type} [Field k] [Field K] [Algebra k K] [Field E]
    {p : ℕ} {z : J → K} {a : (J → Fin p) → K} {U : Finset J}
    {S : Finset (J → Fin p)} {D : Subring K} {L : IntermediateField k K}

open scoped nonZeroDivisors

variable {F : IntermediateField k K} [Algebra F L] [IsScalarTower F L K]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]

theorem noetherian (h : Arrangement.Normal D F) : IsNoetherianRing (normRing D L) := by
  let _ := h.embed.toAlgebra
  have := h.fractionRing
  have := h.normal
  have := h.noetherian
  have sub : D ≤ L.toSubring := h.le.trans
    (show F.toSubring ≤ L.toSubring from layer_sub)
  let _ := (Subring.inclusion sub).toAlgebra
  let _ := (Subring.inclusion (norm_base sub)).toAlgebra
  have ns : normRing D L ≤ L.toSubring := inf_le_left
  let _ := (Subring.inclusion ns).toAlgebra
  have : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq fun a => by
    apply (algebraMap L K).injective
    exact IsScalarTower.algebraMap_apply F L K (h.embed a)
  have : IsScalarTower D (normRing D L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower D L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegralClosure (normRing D L) D L := by
    refine ⟨Subring.inclusion_injective ns,fun {x} => ⟨fun m => ?_,?_⟩⟩
    · exact ⟨⟨x.val,x.2,m.algebraMap⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact IsIntegral.tower_bot (algebraMap L K).injective y.2.2
  have := IsIntegralClosure.finite D F L (normRing D L)
  exact IsNoetherianRing.of_finite D _

omit [Algebra.IsSeparable F L] in
theorem multiply (h : Arrangement.Normal D F) {x : K} (m : x ∈ L) :
    ∃ d ∈ D, d ≠ 0 ∧ d * x ∈ normRing D L := by
  let _ := h.embed.toAlgebra
  have := h.fractionRing
  have : IsScalarTower D F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have alg : IsIntegral F x :=
    (Algebra.IsIntegral.isIntegral (R := F) (⟨x,m⟩ : L)).algebraMap
  obtain ⟨u,v⟩ := IsIntegral.exists_multiple_integral_of_isLocalization D⁰ x alg
  refine ⟨u.val.val,u.val.2,?_,L.mul_mem (layer_sub (h.le u.val.2)) m,v⟩
  exact fun e => nonZeroDivisors.ne_zero u.2 (Subtype.ext e)

end Axis

end CatLib.Frobenius.External.Companion.Specialization
