/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:19:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSharp

/-! # Surjective projections of a minimal first packet -/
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

variable {B}

theorem projected_steps (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (f : intertwining B p q M) (onto : Function.Surjective f.val) :
    Steps M (back r M) (motionRange M) := by
  have pow (j) (k : ℕ) (v : B) :
      (M j ^ k) (f.val v) = f.val (B.ρ ((D j)^k) v) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',pow_succ',map_mul,End.mul_apply,End.mul_apply,ih,f.property j]
  have id (j) (v : W) : (M j ^ r) v = v := by
    obtain ⟨v,rfl⟩ := onto v
    rw [pow,step_power ok,map_one,End.one_apply]
  constructor
  · intro j v
    rw [back,← End.mul_apply,← pow_succ',Nat.sub_add_cancel hr,id]
  · intro j v
    rw [back,← End.mul_apply,← pow_succ,Nat.sub_add_cancel hr,id]
  exact fun j v => ⟨v,rfl⟩

variable [FiniteDimensional ℂ B] [FiniteDimensional ℂ W] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ j : S, p ≤ j) (seven : 7 ≤ S.card) (dim : finrank ℂ W = S.card - 2)

include w pq qc first seven dim

theorem projected_sharp (f : intertwining B p q M) (onto : Function.Surjective f.val)
    {u : W} (nz : u ≠ 0) (mem : ∀ j ∈ active p q, u ∈ motionRange M j) :
    Sharp r (active p q) M (ℂ ∙ u) := by
  have pos : 0 < finrank ℂ (intertwining B p q M) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro z
    obtain ⟨a,ha⟩ := onto u
    exact nz (ha.symm.trans (DFunLike.congr_fun (show f.val = 0 from z.le f.property) a))
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,projected_steps w.ok w.level f onto,?_⟩
  · rw [active_card pq.lt.ne]; omega
  · rw [active_card pq.lt.ne,dim]
  · exact finrank_span_singleton nz
  · exact fun j hj => (Submodule.span_singleton_le_iff_mem _ _).mpr (mem j hj)
  · intro j hj
    simp only [active,Finset.mem_erase] at hj
    have h := (motion_bounds w (.inl pq) M hj.2.1 hj.1).2
    have := Nat.le_mul_of_pos_right (S.card - 4) pos
    unfold motionRange
    omega
  · apply top_unique
    intro v _
    exact range_le w pq M (total p q M) (fun _ ip iq => image_le M ip iq) f (onto v)
  intro j hj
  exact pos.trans_le (chain_tests w p q c pq qc first _ M [j]
    (by simpa using active_after pq first hj) (by simp))

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
