/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:44:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCompress

/-! # Certificates by two linear identities without a kernel inclusion -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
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

section
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem factor_through (L : U →ₗ[ℂ] V) (Q : U →ₗ[ℂ] W)
    (h : ∀ u, L u = 0 → Q u = 0) : ∃ P : V →ₗ[ℂ] W, P.comp L = Q := by
  obtain ⟨s,hs⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨P,hP⟩ := (Q.comp s).exists_extend
  refine ⟨P,LinearMap.ext fun u => ?_⟩
  have id : L (s (L.rangeRestrict u)) = L u :=
    congrArg Subtype.val (LinearMap.congr_fun hs (L.rangeRestrict u))
  have kill := h (s (L.rangeRestrict u) - u) (by rw [map_sub,id,sub_self])
  rw [map_sub,sub_eq_zero] at kill
  exact (LinearMap.congr_fun hP (L.rangeRestrict u)).trans kill

end

variable {s : FaceList n S}

def readings (i : S) (t : Finset (FaceEntry r s)) : B →ₗ[ℂ] (↥t → B) :=
  LinearMap.pi fun a : ↥t => periodMap B i a.val.2.val

def changes (t : Finset (FaceEntry r s)) : (↥s → B) →ₗ[ℂ] (↥t → B) :=
  LinearMap.pi fun a : ↥t => (B.ρ (endpoint n r a.val.2.val) - 1).comp (LinearMap.proj a.val.1)

theorem tested_iff (t : Finset (FaceEntry r s)) {v : B} :
    v ∈ tested B i s t ↔ ∃ z : ↥s → B, readings B i t v = changes B t z := by
  rw [tested,Submodule.mem_map]
  constructor
  · rintro ⟨⟨u,z⟩,h,e⟩
    change u = v at e
    subst u
    simp only [Submodule.mem_iInf] at h
    exact ⟨z,funext fun a => sub_eq_zero.mp (h a.val a.property)⟩
  rintro ⟨z,h⟩
  refine ⟨(v,z),?_,rfl⟩
  simp only [Submodule.mem_iInf]
  exact fun a ha => sub_eq_zero.mpr (congrFun h ⟨a,ha⟩)

/-- A linear combination of word equations eliminates all the auxiliary
variables and recovers the input vector modulo the two fixed spaces. -/
theorem elimination_iff (i : S) (t : Finset (FaceEntry r s)) :
    tested B i s t ≤ adjustments B i ↔
      ∃ P : (↥t → B) →ₗ[ℂ] B ⧸ adjustments B i,
        P.comp (readings B i t) = (adjustments B i).mkQ ∧ P.comp (changes B t) = 0 := by
  let R := readings B i t
  let L := changes B t
  let C := adjustments B i
  constructor
  · intro h
    let D := R.coprod L
    let Q := C.mkQ.comp (LinearMap.fst ℂ B (↥s → B))
    have kill (u : B × (↥s → B)) (zero : D u = 0) : Q u = 0 := by
      change R u.1 + L u.2 = 0 at zero
      apply (Submodule.Quotient.mk_eq_zero C).mpr
      apply h
      exact (tested_iff B t).mpr ⟨-u.2,by rw [map_neg]; exact eq_neg_of_add_eq_zero_left zero⟩
    obtain ⟨P,hP⟩ := factor_through D Q kill
    refine ⟨P,LinearMap.ext fun v => ?_,LinearMap.ext fun z => ?_⟩
    · have e : P (R v + L 0) = C.mkQ v := LinearMap.congr_fun hP (v,0)
      rwa [map_zero,add_zero] at e
    have e : P (R 0 + L z) = C.mkQ 0 := LinearMap.congr_fun hP (0,z)
    rwa [map_zero,zero_add,map_zero] at e
  rintro ⟨P,hP,zero⟩ v hv
  obtain ⟨z,hz⟩ := (tested_iff B t).mp hv
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact (LinearMap.congr_fun hP v).symm.trans
    ((congrArg P hz).trans (LinearMap.congr_fun zero z))


end CatLib.Frobenius.External.Chord.PacketTest
