/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:16:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdicMatrices
public import CatLib.FusionCategory.Frobenius.PrimeToKernel
import Mathlib.Topology.Algebra.Group.Matrix

/-! # One finite quotient detects all inertia of a prescribed order

The geometric sum of length r is invertible in a neighborhood of the
identity in characteristic zero. Therefore an element of order dividing r
in that neighborhood must be the identity. The open normal subgroup can
be enlarged to contain the entire kernel of the representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {G V L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [NormedField L] [CharZero L] {κ : ℂ ≃+* L} {ρ : Representation ℂ G V} {r : ℕ}

theorem PlaceContinuous.torsion_cover (c : PlaceContinuous κ.toRingHom ρ)
    (hr : 0 < r) : ∃ N : OpenNormalSubgroup G,
      (∀ g, ρ g = 1 → g ∈ N) ∧ ∀ g ∈ N, ρ (g^r) = 1 → ρ g = 1 := by
  let f := (Units.coeHom _).comp (adicMatrices κ ρ)
  have cf : Continuous f := adicMatrices.cont (κ := κ) c
  let S := fun g => ∑ i ∈ Finset.range r, (f g)^i
  have cs : Continuous S := continuous_finsetSum _ (fun i _ => cf.pow i)
  have one : (S 1).det ≠ 0 := by
    have a : S 1 = (r : L) • (1 : Matrix (Fin (finrank ℂ V)) _ L) := by
      simp [S,Nat.cast_smul_eq_nsmul]
    rw [a,Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne')
  obtain ⟨H,k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne_fun cs.matrix_det continuous_const) one
  let N : OpenNormalSubgroup G := ⟨⟨H.toSubgroup ⊔ ρ.asGroupHom.ker,
    Subgroup.isOpen_mono le_sup_left H.isOpen⟩,inferInstance⟩
  refine ⟨N,fun g h => (show ρ.asGroupHom.ker ≤ N.toSubgroup from le_sup_right)
    (show g ∈ ρ.asGroupHom.ker from Units.ext h),?_⟩
  intro g hg e
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ H.toSubgroup ⊔ ρ.asGroupHom.ker from hg)
  have z : ρ b = 1 := congrArg Units.val (show ρ.asGroupHom b = 1 from hb)
  rw [map_pow ρ,map_mul ρ,z,mul_one] at e
  rw [map_mul ρ,z,mul_one]
  apply (matrixPlace V κ).injective
  rw [map_one]
  change f a = 1
  have u : IsUnit (S a) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (k ha))
  apply sub_eq_zero.mp
  apply u.mul_left_cancel
  have power : f a ^ r = 1 := (map_pow (matrixPlace V κ) (ρ a) r).symm.trans
    ((congrArg _ e).trans (map_one _))
  rw [mul_zero,show S a * (f a - 1) = _ from geom_sum_mul (f a) r,power,sub_self]

/-- Pro-p inertia dies if the group image has bounded order prime to p.
Only the underlying map to matrices needs to be continuous. -/
theorem prime_power_trivial {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M]
    {p : ℕ} (f : G →* M) (c : Continuous f) {g : G}
    (primary : ∀ N : OpenNormalSubgroup G, ∃ n, g^(p^n) ∈ N)
    (hr : 0 < r) (cop : p.Coprime r) (t : f g ^ r = 1) : f g = 1 := by
  let D := Set.range (fun i : Fin r => f g ^ (i : ℕ)) \ {1}
  have cl : IsClosed D := ((Set.finite_range _).sdiff).isClosed
  obtain ⟨N,u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (cl.isOpen_compl.preimage c) (show f 1 ∉ D from fun h => h.2 (map_one f))
  obtain ⟨n,h⟩ := primary N
  have eq : f g ^ (p^n) = 1 := by
    by_contra ne
    apply u h
    rw [map_pow]
    refine ⟨⟨⟨p^n % r,Nat.mod_lt _ hr⟩,?_⟩,ne⟩
    change f g ^ (p^n % r) = f g ^ (p^n)
    conv_rhs => rw [← Nat.mod_add_div (p^n) r,pow_add,pow_mul,t,one_pow,mul_one]
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((cop.pow_left n).gcd_eq_one ▸
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one eq) (orderOf_dvd_of_pow_eq_one t)))

end CatLib.Frobenius.External.Companion
