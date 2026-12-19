/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:04:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTraceDual

/-! # Reciprocal eigenspaces of a periodic operator preserving a perfect pairing -/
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
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : End ℂ V) (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (perfect : ∀ v : V, v ≠ 0 → ∃ z, β v z ≠ 0)
    (inv : ∀ v z, β (L v) (L z) = β v z) (ss : L.IsSemisimple)

omit [FiniteDimensional ℂ V] in
theorem periodic_semisimple (hr : 0 < r) (per : L ^ r = 1) : L.IsSemisimple := by
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (n := r) (Nat.cast_ne_zero.mpr hr.ne')
      one_ne_zero).squarefree
  simp [per]

include inv in
omit [FiniteDimensional ℂ V] in
theorem weight_orthogonal {a d : ℂ} (ne : a*d ≠ 1) {v z : V}
    (hv : v ∈ L.eigenspace a) (hz : z ∈ L.eigenspace d) : β v z = 0 := by
  have e := inv v z
  rw [End.mem_eigenspace_iff.mp hv,End.mem_eigenspace_iff.mp hz,map_smul β,
    LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at e
  exact (mul_eq_zero.mp (show (a*d-1)*β v z = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr ne)

include inv perfect ss

theorem weight_partner (a : ℂ) (v : V) (hv : v ∈ L.eigenspace a) (ne : v ≠ 0) :
    ∃ z ∈ L.eigenspace a⁻¹, β v z ≠ 0 := by
  by_contra! all
  have h : ⊤ ≤ LinearMap.ker (β v) := by
    rw [← ss.iSup_eigenspace_eq_top]
    apply iSup_le
    intro d z hz
    by_cases e : a*d = 1
    · rw [eq_inv_of_mul_eq_one_right e] at hz
      exact all z hz
    exact weight_orthogonal L β inv e hv hz
  obtain ⟨z,nz⟩ := perfect v ne
  exact nz (h (show z ∈ (⊤ : Submodule ℂ V) from trivial))

theorem weight_le (a : ℂ) : finrank ℂ (L.eigenspace a) ≤ finrank ℂ (L.eigenspace a⁻¹) := by
  let U := L.eigenspace a
  let W := L.eigenspace a⁻¹
  let F : ↥U →ₗ[ℂ] (↥W →ₗ[ℂ] ℂ) := {
    toFun u := (β u.val).comp W.subtype
    map_add' u v := by ext z; simp
    map_smul' t u := by ext z; simp }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u zero
    apply Subtype.ext
    by_contra ne
    obtain ⟨z,hz,nz⟩ := weight_partner L β perfect inv ss a u.val u.property ne
    exact nz (LinearMap.congr_fun zero ⟨z,hz⟩)
  simpa only [finrank_linearMap,finrank_self,mul_one] using LinearMap.finrank_le_finrank_of_injective inj

theorem reciprocal_rank (a : ℂ) : finrank ℂ (L.eigenspace a) = finrank ℂ (L.eigenspace a⁻¹) :=
  le_antisymm (weight_le L β perfect inv ss a)
    (by have h := weight_le L β perfect inv ss a⁻¹; rwa [inv_inv a] at h)
end

end CatLib.Frobenius.External.Chord.PacketTest
