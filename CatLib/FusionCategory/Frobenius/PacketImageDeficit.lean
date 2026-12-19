/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:58:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordBoundary

/-! # Motion images contain no nonzero invariant subspace -/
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

variable {B} [FiniteDimensional ℂ B] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q)
include w pq

theorem stable_packet (L : Submodule ℂ B)
    (stable : ∀ i ∈ active p q, ∀ v ∈ L, B.ρ (D i) v ∈ L) :
    ∃ U : Subrepresentation (part B N), U.toSubmodule = L := by
  have keep (i : S) : L ≤ L.comap (B.ρ (D i)) := by
    intro v hv
    by_cases off : i = p ∨ i = q
    · have e := difference b (D i) v 0
      rw [inactive w pq i off,inactive w pq i off,sub_zero] at e
      change B.ρ (D i) v ∈ L
      rwa [← e]
    exact stable i (by simp [active,(not_or.mp off).1,(not_or.mp off).2]) v hv
  let M (i : S) := L.mapQ L (B.ρ (D i)) (keep i)
  let f : intertwining B p q M := ⟨L.mkQ,fun _ _ => rfl⟩
  refine ⟨⟨L,fun g v hv => ?_⟩,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero L).mp
    (kernel_stable f w.ok w.level g ((Submodule.Quotient.mk_eq_zero L).mpr hv))

/-- Every nonzero invariant subspace incurs a codimension cost inside every
active motion image. Splitting over the packet is enough, even for a reducible U. -/
theorem image_deficit (U : Subrepresentation (part B N))
    (i : S) (hi : i ∈ active p q) :
    (S.card - 4) * finrank ℂ (intertwining B p q (matrices B p q U)) +
      finrank ℂ ↥(U.toSubmodule ⊓ LinearMap.range (B.ρ (D i) - 1)) ≤
        finrank ℂ U.toSubmodule := by
  let : (N).Normal := packet_normal w.ok pq w.level
  have irr := w.irr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  obtain ⟨f,hf,eq⟩ := Constituent.split ss U
  let M := matrices B p q U
  have le : U.toSubmodule ⊓ LinearMap.range (B.ρ (D i) - 1) ≤
      (LinearMap.range (M i - 1)).map U.toSubmodule.subtype := by
    rintro v ⟨hv,z,hz⟩
    have mem : f ∈ intertwining B p q M := fun j a => eq ⟨_,motion_mem j⟩ a
    have hit : (M i - 1) (f z) = (⟨v,hv⟩ : U.toSubmodule) := by
      change B.ρ (D i) z - z = v at hz
      rw [LinearMap.sub_apply,End.one_apply,← mem i z,← map_sub,hz]
      exact hf ⟨v,hv⟩
    exact ⟨⟨v,hv⟩,⟨_,hit⟩,rfl⟩
  have le' := Submodule.finrank_mono le
  rw [Submodule.finrank_map_subtype_eq] at le'
  simp only [active,Finset.mem_erase] at hi
  exact (Nat.add_le_add_left le' _).trans
    (motion_bounds w (.inl pq) M hi.2.1 hi.1).2

theorem no_stable_image (L : Submodule ℂ B)
    (stable : ∀ j ∈ active p q, ∀ v ∈ L, B.ρ (D j) v ∈ L)
    {i : S} (hi : i ∈ active p q) (sub : L ≤ LinearMap.range (B.ρ (D i) - 1)) :
    L = ⊥ := by
  obtain ⟨U,rfl⟩ := stable_packet w pq L stable
  by_cases e : U = ⊥
  · rw [e]; rfl
  have le := image_deficit w pq U i hi
  rw [inf_eq_left.mpr sub] at le
  have pos := Nat.mul_pos (show 0 < S.card - 4 by have := w.size; omega)
    (multiplicity_pos w (.inl pq) U e)
  omega


end CatLib.Frobenius.External.Chord.PacketTest
