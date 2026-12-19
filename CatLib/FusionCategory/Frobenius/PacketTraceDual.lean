/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:03:50 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.FieldTheory.Separable
public import CatLib.FusionCategory.Frobenius.PacketSectorDetection

/-! # The trace pairing on the endomorphisms of a semisimple packet -/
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
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (ss : ρ.IsSemisimpleRepresentation)
include ss

/-- Split the kernel and image equivariantly. The choice of an ordinary
section of the image does not matter after removing its kernel component. -/
theorem split_endomorphism (F : End ℂ V)
    (eq : ∀ h : G, ∀ v, F (ρ h v) = ρ h (F v)) :
    ∃ U : End ℂ V, (∀ h : G, ∀ v, U (ρ h v) = ρ h (U v)) ∧
      ∃ π : V →ₗ[ℂ] LinearMap.range F, (∀ v : LinearMap.range F, π v = v) ∧
        F * U = (LinearMap.range F).subtype.comp π := by
  let K : Subrepresentation ρ := {
    toSubmodule := LinearMap.ker F
    apply_mem_toSubmodule := by
      intro h v hv
      change F (ρ h v) = 0
      rw [eq,show F v = 0 from hv,map_zero] }
  let I : Subrepresentation ρ := {
    toSubmodule := LinearMap.range F
    apply_mem_toSubmodule := by
      rintro h _ ⟨v,rfl⟩
      exact ⟨ρ h v,eq h v⟩ }
  obtain ⟨p,hp,pe⟩ := Constituent.split ss K
  obtain ⟨π,hπ,πe⟩ := Constituent.split ss I
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let C := LinearMap.id (R := ℂ) (M := V) - K.toSubmodule.subtype.comp p
  let L : End ℂ V := s.comp π
  have back (v : V) : F (L v) = (π v).val :=
    congrArg Subtype.val (show F.rangeRestrict (s (π v)) = π v from LinearMap.congr_fun hs _)
  have act (h : G) (v : V) : C (ρ h v) = ρ h (C v) := by
    change ρ h v - (p (ρ h v)).val = ρ h (v - (p v).val)
    rw [pe,map_sub]; rfl
  refine ⟨C.comp L,?_,π,hπ,?_⟩
  · intro h v
    have zero : L (ρ h v) - ρ h (L v) ∈ K.toSubmodule := by
      change F _ = 0
      rw [map_sub,back,eq,back,πe]
      exact sub_self _
    have proj : (p (L (ρ h v) - ρ h (L v))).val = L (ρ h v) - ρ h (L v) :=
      congrArg Subtype.val (hp ⟨_,zero⟩)
    change C (L (ρ h v)) = ρ h (C (L v))
    rw [← act,← sub_eq_zero,← map_sub]
    exact sub_eq_zero.mpr proj.symm
  ext v
  change F (L v - (p (L v)).val) = (π v).val
  rw [map_sub,back,show F (p (L v)).val = 0 from (p (L v)).property,sub_zero]

theorem trace_partner [FiniteDimensional ℂ V] (F : End ℂ V) (ne : F ≠ 0)
    (eq : ∀ h : G, ∀ v, F (ρ h v) = ρ h (F v)) :
    ∃ U : End ℂ V, (∀ h : G, ∀ v, U (ρ h v) = ρ h (U v)) ∧ LinearMap.trace ℂ V (F * U) ≠ 0 := by
  obtain ⟨U,hU,π,hπ,step⟩ := split_endomorphism ρ ss F eq
  have id : π.comp (LinearMap.range F).subtype = LinearMap.id := LinearMap.ext hπ
  have pos := Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp ne)
  refine ⟨U,hU,?_⟩
  rw [step,LinearMap.trace_comp_comm',id,LinearMap.trace_id]
  exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt pos)
end

end CatLib.Frobenius.External.Chord.PacketTest
