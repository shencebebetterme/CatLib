/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:47:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordClass

/-! # Finitely many cut representatives when all marks are active -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open ArtinBraid Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "F" => incident (S := S) n r i

abbrev MarkSubset (n : ℕ) := ↥(Finset.Icc 1 n).powerset

def faceKey (f : OrderedFace n S) : Equiv.Perm (Fin n) × MarkSubset n × MarkSubset n :=
  (endpointPerm n f.braid,
    ⟨inner f.marks f.i f.j,Finset.mem_powerset.mpr ((inner_le _ _ _).trans f.valid)⟩,
    ⟨outer f.marks f.i f.j,Finset.mem_powerset.mpr ((outer_le _ _ _).trans f.valid)⟩)

theorem finite_keys (n : ℕ) (S : Finset ℕ) :
    ∃ s : Finset (OrderedFace n S), ∀ f : OrderedFace n S,
      ∃ h ∈ s, faceKey h = faceKey f := by
  let pick (k : Set.range (faceKey (n := n) (S := S))) := k.property.choose
  let := Fintype.ofFinite (Set.range (faceKey (n := n) (S := S)))
  refine ⟨Finset.univ.image pick,fun f => ?_⟩
  let k : Set.range faceKey := ⟨faceKey f,f,rfl⟩
  exact ⟨pick k,Finset.mem_image_of_mem _ (Finset.mem_univ k),k.property.choose_spec⟩

theorem reorder_by_pure (a : (endpointPerm n).ker) (g : Ordered r n) :
    reorder r a.val g = projection r _ a * g * (projection r _ a)⁻¹ := by
  obtain ⟨x,rfl⟩ := projection_surjective r _ g
  rw [← map_inv,← map_mul,← map_mul]
  rfl

theorem cut_conjugate (full : orderedMoving (n := n) r 1 S = ⊤)
    {f h : OrderedFace n S} (e : faceKey h = faceKey f) :
    ∃ g : G, ∀ x ∈ f.cut r, g * x * g⁻¹ ∈ h.cut r := by
  have perm : endpointPerm n h.braid = endpointPerm n f.braid := congrArg Prod.fst e
  have inside : inner h.marks h.i h.j = inner f.marks f.i f.j :=
    congrArg (fun t => t.2.1.val) e
  have outside : outer h.marks h.i h.j = outer f.marks f.i f.j :=
    congrArg (fun t => t.2.2.val) e
  let a : (endpointPerm n).ker := ⟨h.braid * f.braid⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,perm,mul_inv_cancel]⟩
  have move : (f.branch r).map (reorder r a.val) = h.branch r := by
    unfold OrderedFace.branch
    rw [Subgroup.map_sup,map_reorder,map_reorder,inside,outside,
      show a.val * f.braid = h.braid by exact inv_mul_cancel_right _ _]
  let g : G := ⟨projection r _ a,by rw [full]; trivial⟩
  refine ⟨g,fun x hx => ?_⟩
  change projection r _ a * x.val * (projection r _ a)⁻¹ ∈ h.branch r
  rw [← reorder_by_pure,← move]
  exact ⟨x.val,hx,rfl⟩


end CatLib.Frobenius.External.Chord.PacketTest
