/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:19:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossPlanes
public import CatLib.FusionCategory.Frobenius.PacketSharpProjection

/-! # The exchanged target is unchanged under every interior twist -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

namespace Extremal
open Defect

variable {B} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ j : S, p ≤ j) (seven : 7 ≤ S.card) (dim : finrank ℂ W = S.card - 2)

include w pq qc first seven dim

theorem projected_coherent (f : intertwining B p q M) (onto : Function.Surjective f.val) :
    ∃ I : Submodule ℂ W, Coherent r (active p q) M I := by
  obtain ⟨y,z,steps,tail⟩ := common_pair w pq qc first
  let u := z - y
  have nz : f.val u ≠ 0 := by
    intro e
    have zero : f = 0 := by
      apply cyclic_of_steps w (.inl pq) y f
      intro j
      by_cases off : j = p ∨ j = q
      · rw [inactive w pq j off,sub_self,map_zero]
      rw [steps j (not_or.mp off).1 (not_or.mp off).2]
      exact e
    have h : (⊤ : Submodule ℂ W) = ⊥ := by
      apply bot_unique
      intro v _
      obtain ⟨a,rfl⟩ := onto v
      rw [zero]
      rfl
    have t := congrArg (fun X : Submodule ℂ W => finrank ℂ X) h
    simp only [finrank_top,finrank_bot] at t
    omega
  have mem {R : S → End ℂ W} (g : intertwining B p q R) (j : S) (hj : j ∈ active p q) :
      g.val u ∈ motionRange R j := by
    simp only [active,Finset.mem_erase] at hj
    unfold u
    rw [← steps j hj.2.1 hj.1]
    exact displacement w R j y g
  refine ⟨ℂ ∙ f.val u,projected_sharp w pq qc first seven dim f onto nz (mem f),?_⟩
  intro a ha d hd ad
  have qa := active_after pq first ha
  let g : intertwining B p q (recut r M a d) :=
    ⟨_,recut_intertwines w.ok w.level pq first qa ad.le f⟩
  have eq (v : B) : g.val v = f.val (B.ρ (T a d) v) := by
    change f.val (B.ρ (cutTwist n r p a d) v) = _
    rw [cutTwist,ite_eq_right ad.ne]
  have surj : Function.Surjective g.val := by
    intro v
    obtain ⟨t,rfl⟩ := onto v
    exact ⟨B.ρ (T a d)⁻¹ t,by rw [eq,B.ρ.self_inv_apply]⟩
  have same : g.val u = f.val u := by
    obtain ⟨hy,hz⟩ := tail a d qa ad
    unfold u
    rw [eq,← difference b,hz,hy]
  exact projected_sharp w pq qc first seven dim g surj nz
    (fun j hj => same ▸ mem g j hj)

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
