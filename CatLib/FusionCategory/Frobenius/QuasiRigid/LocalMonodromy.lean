/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:50:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PowerSpectrum

/-! # The local monodromy theorem from the two tame relations

An open subgroup kills the wild commutators and Frobenius errors. On a smaller subgroup, the finite list of possible eigenvalues excludes every value except one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {I N : Subgroup G} {ρ τ : Representation ℂ G V}

open Filter Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [FiniteDimensional ℂ V] {l : ℕ} [Fact l.Prime] {κ : ℂ ≃+* PadicAlgCl l}
variable [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {p q : ℕ}


theorem small_primary (c : PlaceContinuous κ.toRingHom ρ) (hp : l.Coprime p) :
    ∃ N : OpenNormalSubgroup G, ∀ g ∈ N, Primary p g → ρ g = 1 := by
  let f := (Units.coeHom _).comp (adicMatrices κ ρ)
  have c' : Continuous f := adicMatrices.cont (κ := κ) c
  obtain ⟨N,h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (nearOne_open.preimage c') (by
      change nearOne (f 1)
      rw [map_one]
      intro i j
      simp)
  refine ⟨N,fun g hg a => (matrixPlace V κ).injective ?_⟩
  rw [map_one]
  apply small_power_limit hp (h hg)
  simpa only [Function.comp_def,map_pow,map_one] using (c'.tendsto 1).comp a

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem avoid_eigen (c : PlaceContinuous κ.toRingHom ρ) {z : ℂ} (hz : z ≠ 1) :
    ∀ᶠ g in 𝓝 1, ¬ End.HasEigenvalue (ρ g) z := by
  let e := matrixPlace V κ
  let f := (Units.coeHom _).comp (adicMatrices κ ρ)
  let Z := algebraMap ℂ (End ℂ V) z
  have o : IsUnit (Z - ρ 1) := by
    have h := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz)).map (algebraMap ℂ (End ℂ V))
    rw [map_one]
    rwa [map_sub,map_one] at h
  have c' : Continuous f := adicMatrices.cont (κ := κ) c
  have a := isOpen_ne_fun ((continuous_const (y := e Z)).sub c').matrix_det
    (continuous_const (y := 0))
  have b : (e Z - f 1).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (by
      rw [← show e (Z - ρ 1) = e Z - f 1 from map_sub e _ _]
      exact o.map e))
  filter_upwards [a.mem_nhds b] with g hg
  rw [End.hasEigenvalue_iff_mem_spectrum,spectrum.mem_iff,not_not]
  have t := ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg)).map e.symm
  change IsUnit (e.symm (e Z - e (ρ g))) at t
  rwa [map_sub,e.symm_apply_apply,e.symm_apply_apply] at t

theorem small_power (c : PlaceContinuous κ.toRingHom ρ) (hq : 1 < q) :
    ∃ N : OpenNormalSubgroup G, ∀ g ∈ N, ∀ a, ρ (a*g*a⁻¹) = ρ g ^ q →
      IsNilpotent (ρ g - 1) := by
  let S := (rootsUpTo (q ^ finrank ℂ V)).erase 1
  have v : ∀ᶠ g in 𝓝 1, ∀ z : S, ¬ End.HasEigenvalue (ρ g) z.val :=
    eventually_all.mpr (fun z => avoid_eigen c (Finset.mem_erase.mp z.2).1)
  obtain ⟨W,b,o,w⟩ := mem_nhds_iff.mp v
  obtain ⟨N,h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o w
  refine ⟨N,fun g hg a e => unipotent_of_eigen fun z t => ?_⟩
  by_contra u
  have s := eigen_bound ((Group.isUnit g).map ρ) hq (fun _ => power_eigen e) t
  exact b (h hg) ⟨z,Finset.mem_erase.mpr ⟨u,s⟩⟩ t



structure Relations (p : ℕ) (I : Subgroup G) : Prop where
  closed : IsClosed (I : Set G)
  abelian : ∀ g ∈ I, ∀ a ∈ I, Primary p (g⁻¹ * (a * g * a⁻¹))
  power : ∃ (q : ℕ) (a : G), 1 < q ∧ ∀ g ∈ I, Primary p ((g ^ q)⁻¹ * (a * g * a⁻¹))

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] in
theorem conj_eq {N : OpenNormalSubgroup G} (h : ∀ g ∈ N, Primary p g → ρ g = 1)
    {g : G} (hg : g ∈ N) (a : G) (q : ℕ) (e : Primary p ((g ^ q)⁻¹ * (a * g * a⁻¹))) :
    ρ (a * g * a⁻¹) = (ρ g) ^ q := by
  have c : a * g * a⁻¹ ∈ N.toSubgroup := (inferInstance : N.toSubgroup.Normal).conj_mem g hg a
  have d := h _ (N.mul_mem (N.inv_mem (N.toSubgroup.pow_mem hg q)) c) e
  have z := congrArg (ρ (g ^ q) * ·) d
  rwa [← map_mul,mul_inv_cancel_left,mul_one,map_pow] at z

theorem Relations.monodromy (r : Relations p I) (hp : l.Coprime p)
    (c : PlaceContinuous κ.toRingHom ρ) :
    ∃ N : OpenNormalSubgroup G, UnipotentOn ρ I N.toSubgroup := by
  obtain ⟨q,a,b,h⟩ := r.power
  obtain ⟨L,s⟩ := small_primary c hp
  obtain ⟨H,t⟩ := small_power c b
  refine ⟨L ⊓ H,fun g hg e => t g e.2 a (conj_eq s e.1 a _ (h g hg)),?_⟩
  intro g hg e y hy
  have u := conj_eq s (g := g) e.1 y 1 (by simpa using r.abelian g hg y hy)
  rw [pow_one] at u
  have d := congrArg (· * ρ y) u
  rw [← map_mul,inv_mul_cancel_right,map_mul] at d
  exact d.symm

end Inertia

end CatLib.Frobenius.External.Companion
