/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:58:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFourSharpness

/-! # A middle motion separates the two common image lines -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

theorem equal_off_axis {i : Fin 4} {v : V} (h : v ∈ LinearMap.range (motion i - 1))
    {j k : Fin 4} (j' : i ≠ j) (k' : i ≠ k) : v j = v k := by
  obtain ⟨x,rfl⟩ := h
  simp only [LinearMap.sub_apply,End.one_apply,Pi.sub_apply,motion_eval,unitVec,
    ite_eq_right j',ite_eq_right k']
  ring

theorem common_constant {i j : Fin 4} (ne : i ≠ j) {v : V}
    (hi : v ∈ LinearMap.range (motion i - 1)) (hj : v ∈ LinearMap.range (motion j - 1)) :
    ∀ k, v k = v i := by
  obtain ⟨l,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 4)).card < Finset.univ.card from
      lt_of_le_of_lt Finset.card_le_two (by simp))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  intro k
  by_cases e : i = k
  · rw [e]
  exact (equal_off_axis hi e (Ne.symm out.1)).trans (equal_off_axis hj (Ne.symm out.2) ne.symm)

theorem separated_lines {i j k : Fin 4} (ji : j ≠ i) (jk : j ≠ k) {v w : V}
    (hi : v ∈ LinearMap.range (motion i - 1)) (hj : v ∈ LinearMap.range (motion j - 1))
    (gj : w ∈ LinearMap.range (motion j - 1)) (gk : w ∈ LinearMap.range (motion k - 1))
    (e : motion j w = v) : v = 0 := by
  have hv := common_constant ji hj hi
  have hw := common_constant jk gj gk
  have h : ∑ t, w t = 4 * w j := by
    rw [Finset.sum_congr rfl (show ∀ t ∈ Finset.univ, w t = w j from fun t _ => hw t)]
    simp
  have z : v i = 0 := by
    rw [← e,motion_eval,h,hw i,show unitVec j i = 0 from ite_eq_right ji]
    ring
  funext t
  exact (hv t).trans ((hv i).symm.trans z)

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
