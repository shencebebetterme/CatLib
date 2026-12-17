/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:15:37 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Modules
public import Mathlib.Data.ENat.Pow

/-! # A formula for pivotal height from the modular S-matrix -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- Pivotal height as an infimum in extended natural numbers. This
includes the empty infimum when the category has no pivotal structure. -/
theorem two_pow_pivotalHeight (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] :
    (2 : ℕ∞) ^ pivotalHeight C = ⨅ p : PivotalStructure C, (slopeOrder p : ℕ∞) := by
  by_cases h : pivotalHeight C = ⊤
  · rw [h, ENat.epow_top (by norm_num)]
    apply le_antisymm _ le_top
    exact le_iInf fun p => ((pivotalHeight_eq_top_iff C).mp h ⟨p⟩).elim
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp h
  have m := pivotalHeight_min_order C hr.symm
  rw [← hr, ENat.epow_natCast]
  have cast : ((2 ^ r : ℕ) : ℕ∞) = 2 ^ r := by simp
  rw [← cast]
  apply le_antisymm
  · exact le_iInf (fun p => Nat.cast_le.mpr (m.2 ⟨p, rfl⟩))
  · obtain ⟨p,e⟩ := m.1
    exact iInf_le_of_le p (le_of_eq (congrArg Nat.cast e))

namespace ModularHeight

attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)
    [Fintype (SimpleClass C)]

include nd in
/-- Theorem D. Keep exactly the invertible rows with nonzero pairing
against the multiplicity vector of the algebra. -/
theorem two_pow_height :
    letI := RightModules.negativeFusion ℂ A h
    letI := SimpleClass.fintype ℂ (RightModules A)
    (2 : ℕ∞) ^ pivotalHeight (RightModules A) =
      ⨅ g : (Skeleton C)ˣ, ⨅ _ : rowSum ℂ r A g ≠ 0, (orderOf (g ^ 2) : ℕ∞) := by
  let := RightModules.negativeFusion ℂ A h
  let := SimpleClass.fintype ℂ (RightModules A)
  rw [two_pow_pivotalHeight]
  have eq := slopeOrders A h r nd
  apply le_antisymm
  · refine le_iInf fun g => le_iInf fun hg => ?_
    obtain ⟨p, he⟩ := (Set.ext_iff.mp eq (orderOf (g ^ 2))).mpr ⟨g, hg, rfl⟩
    exact iInf_le_of_le p (le_of_eq (congrArg Nat.cast he))
  · refine le_iInf fun p => ?_
    obtain ⟨g, hg, he⟩ := (Set.ext_iff.mp eq (slopeOrder p)).mp ⟨p, rfl⟩
    exact iInf_le_of_le g (iInf_le_of_le hg (le_of_eq (congrArg Nat.cast he)))

include nd in
/-- Failure of pivotality is equivalent to vanishing of every invertible row. -/
theorem height_eq_top_iff :
    letI := RightModules.negativeFusion ℂ A h
    letI := SimpleClass.fintype ℂ (RightModules A)
    pivotalHeight (RightModules A) = ⊤ ↔ ∀ g, rowSum ℂ r A g = 0 := by
  let := RightModules.negativeFusion ℂ A h
  let := SimpleClass.fintype ℂ (RightModules A)
  rw [pivotalHeight_eq_top_iff]
  have eq := slopeOrders A h r nd
  constructor
  · intro hp g
    by_contra hn
    obtain ⟨p, _⟩ := (Set.ext_iff.mp eq (orderOf (g ^ 2))).mpr ⟨g, hn, rfl⟩
    exact hp ⟨p⟩
  · rintro hz ⟨p⟩
    obtain ⟨g, hg, _⟩ := (Set.ext_iff.mp eq (slopeOrder p)).mp ⟨p, rfl⟩
    exact hg (hz g)

end ModularHeight
end CatLib
