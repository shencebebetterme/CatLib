/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:45:58 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCoboundary
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Trivializations of an associator on a subgroup

The differential of the multiplication cochain ψ cancels the restriction
of the associator to H.
-/

@[expose] public section
namespace CatLib

/-- A multiplication cochain for a subgroup algebra satisfies
ψ(a,b)ψ(ab,c) = ω(a,b,c)ψ(b,c)ψ(a,bc), or dψ = (ω|H)⁻¹. -/
def IsSubgroupAlgebraCochain {G A : Type*} [Group G] [CommGroup A]
    (ω : G → G → G → A) (H : Subgroup G) (ψ : H → H → A) : Prop :=
  ∀ a b c : H, ψ a b * ψ (a*b) c = ω a b c * (ψ b c * ψ a (b*c))

namespace IsSubgroupAlgebraCochain
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  {H : Subgroup G} {ψ : H → H → A} (h : IsSubgroupAlgebraCochain ω H ψ)
include h

theorem left_unit (b : H) : (ψ 1 1)⁻¹ * ψ 1 b = (ω 1 1 b)⁻¹ := by
  have t := h 1 1 b
  simp only [one_mul, OneMemClass.coe_one] at t
  have eq : ψ 1 1 = ω 1 1 b * ψ 1 b := mul_right_cancel (t.trans (mul_assoc ..).symm)
  rw [eq]
  simp [mul_comm, mul_left_comm]

theorem right_unit (a : H) : (ψ 1 1)⁻¹ * ψ a 1 = ω a 1 1 := by
  have t := h a 1 1
  simp only [mul_one, OneMemClass.coe_one] at t
  have eq : ψ a 1 = ω a 1 1 * ψ 1 1 := mul_right_cancel (t.trans (mul_assoc ..).symm)
  rw [eq]
  simp [mul_comm, mul_assoc]

end IsSubgroupAlgebraCochain

universe u
variable {G A : Type u} [Group G] [CommGroup A] {ω : G → G → G → A}

/-- The subgroup multiplication equation is exactly the change of associator
from the trivial cocycle to the restriction of ω. -/
theorem isSubgroupAlgebraCochain_iff_gauge (H : Subgroup G) (ψ : H → H → A) :
    IsSubgroupAlgebraCochain ω H ψ ↔
      IsAssociatorGauge (fun _ _ _ => 1) (fun a b c : H => ω a b c) ψ := by
  constructor
  · intro h a b c
    rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq']
    simpa only [one_mul, mul_comm (ψ (a*b) c) (ψ a b)] using h a b c
  · intro h a b c
    simpa only [mul_one, mul_assoc] using h.coherence a b c

end CatLib
