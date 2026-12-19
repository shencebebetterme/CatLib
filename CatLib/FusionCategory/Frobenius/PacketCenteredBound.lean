/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:04:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCentered

/-! # Testing the differences from one active motion -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem centered_stable {M : S → End ℂ W} {i : S} (hi : i ∈ active p q)
    {L : Submodule ℂ W} (keep : ∀ j ∈ active p q, ∀ v ∈ L, centered M i j v ∈ L) :
    ∀ j ∈ active p q, ∀ v ∈ L, M j v ∈ L := by
  intro j hj v hv
  have self : M i v ∈ L := by simpa [centered] using keep i hi v hv
  by_cases e : j = i
  · exact e.symm ▸ self
  have t := keep j hj v hv
  rw [centered,ite_eq_right e,LinearMap.add_apply,End.one_apply,LinearMap.sub_apply] at t
  simpa only [add_sub_cancel_left,sub_sub_cancel] using L.sub_mem self (L.sub_mem t hv)

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) {i : S} (hi : i ∈ active p q)
include w pq hi

theorem centered_bound (U : Subrepresentation (part B N)) (a : S → ℂ) :
    let M := centered (matrices B p q U) i
    finrank ℂ (intersection p q M) ≤ quadraticCost p q M a := by
  intro M
  refine le_trans (deviation_bound (active p q) M (intersection p q M) a ?_)
    (Finset.sum_le_sum fun j _ => Submodule.finrank_mono (deviations_le _ _ j))
  intro v hv eigen
  have eq : ℂ ∙ v = ⊥ := by
    refine stable_inside w pq U _ (centered_stable hi ?_) hi
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ((centered_mem hi _).mp hv).1)
    intro j hj y hy
    obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hy
    change M j (z • v) ∈ ℂ ∙ v
    rw [map_smul,eigen j hj]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact Submodule.span_singleton_eq_bot.mp eq


end CatLib.Frobenius.External.Chord.PacketTest
