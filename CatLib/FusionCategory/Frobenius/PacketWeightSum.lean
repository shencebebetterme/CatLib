/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:06:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWeightPair

/-! # Dimension accounting over all roots of a periodic operator -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : End ℂ V)

theorem weight_sum (s : Finset ℂ) :
    finrank ℂ ↥(s.sup L.eigenspace) = ∑ a ∈ s, finrank ℂ (L.eigenspace a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have d : Disjoint (L.eigenspace a) (s.sup L.eigenspace) := by
      rw [Finset.sup_eq_iSup]
      exact L.eigenspaces_iSupIndep.disjoint_biSup (y := (s : Set ℂ)) ha
    have h := Submodule.finrank_sup_add_finrank_inf_eq (L.eigenspace a) (s.sup L.eigenspace)
    rw [d.eq_bot,finrank_bot,add_zero,ih] at h
    rw [Finset.sum_insert ha,Finset.sup_insert,h]

theorem all_weights (hr : 0 < r) (per : L ^ r = 1) :
    (Polynomial.nthRootsFinset r (1 : ℂ)).sup L.eigenspace = ⊤ := by
  apply top_unique
  rw [← (periodic_semisimple L hr per).iSup_eigenspace_eq_top]
  apply iSup_le
  intro a v hv
  by_cases ne : v = 0
  · rw [ne]; exact Submodule.zero_mem _
  have h : L.HasEigenvector a v := ⟨hv,ne⟩
  have e := h.pow_apply r
  rw [per,End.one_apply] at e
  have pow : a ^ r = 1 := sub_eq_zero.mp ((smul_eq_zero.mp
    (show (a^r-1) • v = 0 by rw [sub_smul,one_smul,← e,sub_self])).resolve_right ne)
  exact (Finset.le_sup (f := L.eigenspace)
    ((Polynomial.mem_nthRootsFinset hr (1 : ℂ)).mpr pow)) hv

theorem periodic_rank (hr : 0 < r) (per : L ^ r = 1) :
    (∑ a ∈ Polynomial.nthRootsFinset r (1 : ℂ), finrank ℂ (L.eigenspace a)) = finrank ℂ V := by
  rw [← weight_sum,all_weights L hr per,finrank_top]
end

end CatLib.Frobenius.External.Chord.PacketTest
