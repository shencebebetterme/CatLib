/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:59:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketJointSectors

/-! # Boundary detection from the dimensions of the tail sectors -/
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



theorem sector_identity [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible) :
    1 ≤ finrank ℂ (sectorMaps B l p q c 1) := by
  let f : commutant B p q := ⟨LinearMap.id,fun _ _ => rfl⟩
  have mem : f ∈ sectorMaps B l p q c 1 := by
    intro v hv
    exact End.mem_eigenspace_iff.mpr (by change B.ρ (T c l) v = (1 : ℂ) • v; rw [hv,one_smul])
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  have eq : f = 0 := (Submodule.mem_bot ℂ).mp (h ▸ mem)
  apply (bot_ne_top : (⊥ : Subrepresentation B.ρ) ≠ ⊤)
  apply top_unique
  intro v _
  exact (show v = 0 from LinearMap.congr_fun (congrArg Subtype.val eq) v)

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (six : 6 ≤ S.card) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include ok hr irr six pq qc first last

theorem detect_exchange_sectors (small : ¬ (SectorBounds B l p q c ∧ JointSectors B l p q c)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b loc
  by_contra fail
  choose y hy using omitted B b ok (by omega) loc
  have u : WindowWitness B b y := ⟨hr,ok,by omega,irr,loc,fail,hy⟩
  exact small ⟨sector_bounds u six pq qc first last,joint_sectors u six pq qc first last⟩

/-- Only the eigenvalue one is needed for these two numerical tests. -/
theorem detect_fixed_sector
    (small : finrank ℂ (exchangeSector B l p q c 1) < sectorBase B l p q c 1 + (S.card - 4) ∨
      finrank ℂ (jointSector B l p q c 1) < freeRows B l p q c 1 + (S.card - 5)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply detect_exchange_sectors ok hr irr six pq qc first last
  rintro ⟨u,v⟩
  have pos := sector_identity (l := l) (p := p) (q := q) (c := c) B irr
  rcases small with h|h
  · exact h.not_ge ((Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _).trans (u 1))
  exact h.not_ge ((Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pos) _).trans (v 1))

end CatLib.Frobenius.External.Chord.PacketTest
