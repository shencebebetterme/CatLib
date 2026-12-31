/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:46:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.PermutationRanks

/-! # Unipotence and periodic vectors

A periodic vector for a unipotent operator is fixed. Conversely a complex endomorphism with no eigenvalue other than one is unipotent.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {M : End ℂ V} {r : ℕ} {v : V}

theorem fixed_aux (hr : 0 < r) (fixed : (M ^ r) v = v) {a : ℕ}
    (h : ((M - 1)^a) v = 0) : M v = v := by
  induction a generalizing v with
  | zero => rw [pow_zero,End.one_apply] at h; rw [h,map_zero]
  | succ a ih =>
    rw [pow_succ,End.mul_apply] at h
    have b := ih (v := (M-1) v) (by
      have t : Commute (M^r) (M-1) := ((Commute.refl _).pow_left _).sub_right
        (Commute.one_right _)
      rw [← End.mul_apply,t.eq,End.mul_apply,fixed]) h
    have p (n : ℕ) : (M^n) v = n • (M-1) v + v := by
      induction n with
      | zero => simp
      | succ n hp =>
        rw [pow_succ',End.mul_apply,hp,map_add,map_nsmul,b,succ_nsmul,
          add_assoc,LinearMap.sub_apply,End.one_apply,sub_add_cancel]
    have d : r • (M-1) v = 0 := add_right_cancel (by rw [← p,fixed,zero_add])
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_eq_zero_iff_right (Nat.cast_ne_zero.mpr hr.ne'),
      LinearMap.sub_apply,End.one_apply,sub_eq_zero] at d
    exact d

theorem fixed (h : IsNilpotent (M-1)) (hr : 0 < r) (e : (M ^ r) v = v) : M v = v := by
  obtain ⟨a,ha⟩ := h
  exact fixed_aux hr e (a := a) (by rw [ha,LinearMap.zero_apply])

theorem eigen_one (h : IsNilpotent (M-1)) {z : ℂ} (t : M.HasEigenvalue z) : z = 1 := by
  obtain ⟨v,hv⟩ := t.exists_hasEigenvector
  have he : End.HasEigenvalue (M-1) (z-1) := by
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_,hv.2⟩
    rw [LinearMap.sub_apply,hv.apply_eq_smul,End.one_apply,sub_smul,one_smul]
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (he.isNilpotent_of_isNilpotent h))

open Polynomial
variable [FiniteDimensional ℂ V]

theorem unipotent_of_eigen (h : ∀ z, M.HasEigenvalue z → z = 1) :
    IsNilpotent (M-1) := by
  have d (z) (hz : z ∈ M.charpoly.roots) : X - C z = (X - 1 : Polynomial ℂ) := by
    rw [h z ((End.hasEigenvalue_iff_isRoot_charpoly M _).mpr
      ((mem_roots (LinearMap.charpoly_monic M).ne_zero).mp hz)),map_one]
  have e := Multiset.map_congr (f := fun z => X - C z) (g := fun _ => (X - 1 : Polynomial ℂ))
    (rfl : M.charpoly.roots = _) d
  have a := congrArg (aeval M) (congrArg Multiset.prod e)
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic M),
    Multiset.map_const',Multiset.prod_replicate,LinearMap.aeval_self_charpoly,
    map_pow,map_sub,aeval_X,map_one] at a
  exact ⟨_,a.symm⟩

end Inertia

end CatLib.Frobenius.External.Companion
