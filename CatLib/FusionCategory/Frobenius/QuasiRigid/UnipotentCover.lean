/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:48:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.CyclicCosets
public import CatLib.FusionCategory.Frobenius.SpecializationMap

/-! # Separating unipotent inertia by finite quotients

Local unipotence holds on a union of cosets in inertia. Separate the remaining cosets from the closed set of all unipotent elements, including those outside inertia.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {I N : Subgroup G} {ρ τ : Representation ℂ G V}

open Filter Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [FiniteDimensional ℂ V] {l : ℕ} [Fact l.Prime] {κ : ℂ ≃+* PadicAlgCl l}

omit [IsTopologicalGroup G] in
theorem closed_unipotent (c : PlaceContinuous κ.toRingHom ρ) :
    IsClosed {x | IsNilpotent (ρ x - 1)} := by
  let f := (Units.coeHom _).comp (adicMatrices κ ρ)
  have e : {x | IsNilpotent (ρ x - 1)} =
      {x | (f x - 1) ^ finrank ℂ V = 0} := by
    ext x
    change IsNilpotent (ρ x - 1) ↔ (matrixPlace V κ (ρ x) - 1) ^ finrank ℂ V = 0
    rw [← map_one (matrixPlace V κ),← map_sub,← map_pow,map_eq_zero_iff _ (matrixPlace V κ).injective]
    constructor
    · rintro ⟨n,h⟩
      exact ker_eq_top.mp <| top_unique <| (ker_eq_top.mpr h).symm.le.trans
        (End.ker_pow_le_ker_pow_finrank _ n)
    exact fun h => ⟨_,h⟩
  rw [e]
  exact isClosed_eq (((adicMatrices.cont (κ := κ) c).sub continuous_const).pow _) continuous_const

omit [FiniteDimensional ℂ V] in
theorem unipotent_mul {A B : End ℂ V} (e : Commute A B)
    (a : IsNilpotent (A-1)) (b : IsNilpotent (B-1)) : IsNilpotent (A * B - 1) := by
  have d := e.sub_left (Commute.one_left _)
  have u := (d.mul_left (Commute.refl B)).sub_right (Commute.one_right _)
  simpa only [sub_mul,one_mul,sub_add_sub_cancel] using u.isNilpotent_add (d.isNilpotent_mul_right a) b

variable [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
open scoped Pointwise

omit [FiniteDimensional ℂ V] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem UnipotentOn.closed {N : OpenNormalSubgroup G} (a : UnipotentOn ρ I N.toSubgroup)
    (d : IsClosed (I : Set G)) :
    IsClosed {x : G | x ∈ I ∧ ¬ IsNilpotent (ρ x - 1)} := by
  refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
  by_cases m : x ∈ I
  · have z := of_not_not (fun h => hx ⟨m,h⟩)
    have o : (fun g => x⁻¹ * g) ⁻¹' (N : Set G) ∈ 𝓝 x :=
      (N.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds
        (show x⁻¹*x ∈ N by rw [inv_mul_cancel]; exact N.one_mem)
    filter_upwards [o] with y hy
    rintro ⟨e,n⟩
    have t := I.mul_mem (I.inv_mem m) e
    have r := unipotent_mul (a.commute _ t hy x m).symm z (a.unipotent _ t hy)
    rw [← map_mul,mul_inv_cancel_left] at r
    exact n r
  exact mem_of_superset (d.isOpen_compl.mem_nhds m) (fun g hg b => hg b.1)

theorem UnipotentOn.separate {N : OpenNormalSubgroup G} (a : UnipotentOn ρ I N.toSubgroup)
    (d : IsClosed (I : Set G)) (c : PlaceContinuous κ.toRingHom ρ) :
    ∃ H : OpenNormalSubgroup G, ∀ x ∈ I, ∀ y, x⁻¹ * y ∈ H →
      IsNilpotent (ρ y - 1) → IsNilpotent (ρ x - 1) := by
  have z := (a.closed d).isCompact.inv.mul (closed_unipotent c).isCompact
  obtain ⟨H,t⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    z.isClosed.isOpen_compl (by
      rintro ⟨x,hx,y,hy,e⟩
      have b : x⁻¹ = y := inv_eq_of_mul_eq_one_right e
      exact hx.2 (b.symm ▸ hy))
  refine ⟨H,fun x hx y u hy => ?_⟩
  by_contra b
  exact t u ⟨x⁻¹,by rw [Set.mem_inv,inv_inv]; exact ⟨hx,b⟩,y,hy,rfl⟩

end Inertia

end CatLib.Frobenius.External.Companion
