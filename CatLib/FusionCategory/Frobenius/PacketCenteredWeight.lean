/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:04:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCentered

/-! # Rank lost to changes of primitive at an arbitrary motion -/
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

theorem quotient_dimension (X Y : Submodule ℂ W) (sub : Y ≤ X) :
    finrank ℂ (X.map Y.mkQ) + finrank ℂ Y = finrank ℂ X := by
  have h := (Y.mkQ.comp X.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    Submodule.ker_mkQ,← Submodule.finrank_map_subtype_eq] at h
  have e : (Y.comap X.subtype).map X.subtype = Y := by
    ext v
    exact ⟨fun ⟨_,hy,he⟩ => he ▸ hy,fun hy => ⟨⟨v,sub hy⟩,hy,rfl⟩⟩
  rwa [e] at h

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {i : S} (hi : i ∈ active p q)

include ok size hr irr pq hi

theorem centered_weight {M : S → End ℂ W} (lift : CanLift B p q M) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) +
      finrank ℂ (errorShift M p q i) ≤ finrank ℂ (intersection p q (centered M i)) := by
  have h := error_rank ok size hr irr pq hi lift ⊤ (intersection p q (centered M i))
    (fun _ hv f => error_centered B size pq.lt.ne hi hv f.val)
  rw [finrank_top] at h
  rw [← quotient_dimension _ _ (shift_centered M hi)]
  exact Nat.add_le_add_right h _


end CatLib.Frobenius.External.Chord.PacketTest
