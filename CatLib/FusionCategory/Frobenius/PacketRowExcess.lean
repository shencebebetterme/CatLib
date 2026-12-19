/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:08:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRowCover

/-! # Excess dimension on every cover of the packet generators -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)

include ok size hr irr pq

theorem cover_rank {M : S → End ℂ W} (lift : CanLift B p q M)
    {R V : Finset S} (cover : R ∪ V = active p q)
    (left : R ⊂ active p q) (right : V ⊂ active p q) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ ↥(rowFixed M R ⊔ rowFixed M V) ≤ finrank ℂ (rowFixed M (R ∩ V)) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨P,mem,zero⟩ := cover_injection ok size hr irr pq lift cover left right
    (finBasis ℂ (invisible B))
  let X := rowFixed M (R ∩ V)
  let Y := rowFixed M R ⊔ rowFixed M V
  have sub : Y ≤ X := sup_le
    (fun _ h => rowFixed_mem.mpr fun j hj => rowFixed_mem.mp h j (Finset.mem_inter.mp hj).1)
    (fun _ h => rowFixed_mem.mpr fun j hj => rowFixed_mem.mp h j (Finset.mem_inter.mp hj).2)
  let F := (Y.mkQ.comp P).codRestrict (X.map Y.mkQ)
    (fun f => ⟨P f,mem ⟨_,rfl⟩,rfl⟩)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f h
    exact zero f ((Submodule.Quotient.mk_eq_zero Y).mp (congrArg Subtype.val h))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at le
  exact (Nat.add_le_add_right le _).trans_eq (quotient_dimension X Y sub)

theorem packet_cover_rank (U : Subrepresentation (part B N))
    {R V : Finset S} (cover : R ∪ V = active p q)
    (left : R ⊂ active p q) (right : V ⊂ active p q) :
    let M := matrices B p q U
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ ↥(rowFixed M R ⊔ rowFixed M V) ≤ finrank ℂ (rowFixed M (R ∩ V)) :=
  cover_rank ok size hr irr pq (lift_inside ok hr irr pq U) cover left right


end CatLib.Frobenius.External.Chord.PacketTest
