/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:10:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RealizedLevels

/-! # Reading leading coefficients at a place of a curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing
variable {k E : Type} [Field k] [Field E] {U : ValuationSubring E}
    {j : k →+* ResidueField U} {x y : E} {a b : k}

def Reads (j : k →+* ResidueField U) (x : E) (a : k) : Prop :=
  ∃ u : U, u.val = x ∧ residue U u = j a

namespace Reads

theorem mem (h : Reads j x a) : x ∈ U := by
  obtain ⟨v,rfl,_⟩ := h
  exact v.2

theorem value (h : Reads j x a) {v : U} (e : v.val = x) : residue U v = j a := by
  obtain ⟨z,rfl,p⟩ := h
  exact (congrArg (residue U) (show v = z from Subtype.ext e)).trans p

theorem one (j : k →+* ResidueField U) : Reads j 1 1 := ⟨1,rfl,by rw [map_one,map_one]⟩
theorem zero (j : k →+* ResidueField U) : Reads j 0 0 := ⟨0,rfl,by rw [map_zero,map_zero]⟩

theorem small (j : k →+* ResidueField U) (h : U.valuation x < 1) : Reads j x 0 :=
  ⟨⟨x,(U.valuation_le_one_iff x).mp h.le⟩,rfl,by
    rw [map_zero,residue_eq_zero_iff,U.valuation_lt_one_iff]
    exact h⟩

theorem sub (u : Reads j x a) (v : Reads j y b) : Reads j (x-y) (a-b) := by
  obtain ⟨s,rfl,q⟩ := u
  obtain ⟨t,rfl,r⟩ := v
  exact ⟨s-t,rfl,by rw [map_sub,map_sub,q,r]⟩

theorem add (u : Reads j x a) (v : Reads j y b) : Reads j (x+y) (a+b) := by
  obtain ⟨s,rfl,q⟩ := u
  obtain ⟨t,rfl,r⟩ := v
  exact ⟨s+t,rfl,by rw [map_add,map_add,q,r]⟩

theorem mul (u : Reads j x a) (v : Reads j y b) : Reads j (x*y) (a*b) := by
  obtain ⟨s,rfl,q⟩ := u
  obtain ⟨t,rfl,r⟩ := v
  exact ⟨s*t,rfl,by rw [map_mul,map_mul,q,r]⟩

theorem unit (u : Reads j x a) (nz : a ≠ 0) : U.valuation x = 1 := by
  refine le_antisymm ((U.valuation_le_one_iff x).mpr u.mem) (le_of_not_gt fun t => ?_)
  have v := Reads.small j t
  exact nz (j.injective ((u.value (v := ⟨x,u.mem⟩) rfl).symm.trans (v.value rfl)))

theorem nonzero (u : Reads j x a) (nz : a ≠ 0) : x ≠ 0 :=
  U.valuation.ne_zero_iff.mp ((u.unit nz).symm ▸ one_ne_zero)

theorem div (u : Reads j x a) (v : Reads j y b) (nz : b ≠ 0) : Reads j (x/y) (a/b) := by
  have m : x/y ∈ U := by
    rw [← U.valuation_le_one_iff,map_div₀,v.unit nz,div_one,U.valuation_le_one_iff]
    exact u.mem
  let z : U := ⟨_,m⟩
  have e : z * (⟨_,v.mem⟩ : U) = ⟨_,u.mem⟩ := Subtype.ext (div_mul_cancel₀ _ (v.nonzero nz))
  refine ⟨z,rfl,?_⟩
  rw [map_div₀,eq_div_iff ((map_ne_zero j).mpr nz),← v.value (v := ⟨y,v.mem⟩) rfl,← map_mul,e]
  exact u.value rfl

end Reads

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
