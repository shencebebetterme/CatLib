/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:49:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.UnipotentCover

/-! # A uniform bound on eigenvalues invariant under a power

If an invertible operator of rank d is conjugate to its q-th power, each eigenvalue has order at most q^d. In particular the possible eigenvalues form a fixed finite set.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000

open Module LinearMap
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace Inertia

variable {I N : Subgroup G} {ρ τ : Representation ℂ G V}

open Polynomial
variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem power_eigen {g a : G} {q : ℕ} (h : ρ (a * g * a⁻¹) = ρ g ^ q) {z : ℂ}
    (e : End.HasEigenvalue (ρ g) z) : End.HasEigenvalue (ρ g) (z ^ q) := by
  obtain ⟨v,hv⟩ := (e.pow q).exists_hasEigenvector
  have t := hv.apply_eq_smul
  rw [← h] at t
  have b := congrArg (ρ a⁻¹) t
  rw [← End.mul_apply,← map_mul,mul_assoc,inv_mul_cancel_left,map_mul,End.mul_apply,map_smul] at b
  exact End.hasEigenvalue_of_hasEigenvector (x := ρ a⁻¹ v)
    ⟨End.mem_eigenspace_iff.mpr b,fun p => hv.2 (by
      simpa only [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply,map_zero] using
        congrArg (ρ a) p)⟩

def rootsUpTo (n : ℕ) : Finset ℂ := (Finset.Icc 1 n).biUnion fun m => nthRootsFinset m 1

theorem eigen_bound {M : End ℂ V} (u : IsUnit M) {q : ℕ} (b : 1 < q)
    (p : ∀ z, End.HasEigenvalue M z → End.HasEigenvalue M (z ^ q))
    {z : ℂ} (e : End.HasEigenvalue M z) :
    z ∈ rootsUpTo (q ^ finrank ℂ V) := by
  let d := finrank ℂ V
  let S := M.charpoly.roots.toFinset
  have step (n : ℕ) : End.HasEigenvalue M (z ^ q ^ n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ,pow_mul]; exact p _ ih
  have mem (n : ℕ) : z ^ q ^ n ∈ S := Multiset.mem_toFinset.mpr
    ((mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((End.hasEigenvalue_iff_isRoot_charpoly _ _).mp (step n)))
  let f (i : Fin (d+1)) : S := ⟨_,mem i.val⟩
  have size : Fintype.card S < Fintype.card (Fin (d+1)) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact lt_of_le_of_lt (Multiset.toFinset_card_le _) (by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,charpoly_natDegree]; exact Nat.lt_succ_self d)
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  obtain ⟨a,c,l,r,w⟩ : ∃ a c : ℕ, a < c ∧ c ≤ d ∧ z ^ q ^ a = z ^ q ^ c := by
    rcases lt_or_gt_of_ne ne with k | k
    · exact ⟨i,j,k,Nat.le_of_lt_succ j.isLt,congrArg Subtype.val h⟩
    exact ⟨j,i,k,Nat.le_of_lt_succ i.isLt,congrArg Subtype.val h.symm⟩
  have pos := Nat.sub_pos_of_lt (pow_lt_pow_right₀ b l)
  refine Finset.mem_biUnion.mpr ⟨q ^ c - q ^ a,Finset.mem_Icc.mpr
    ⟨pos,(Nat.sub_le _ _).trans (Nat.pow_le_pow_right b.le r)⟩,(mem_nthRootsFinset pos _).mpr ?_⟩
  have nz : z ≠ 0 := fun t => spectrum.zero_notMem ℂ u
    (t ▸ End.hasEigenvalue_iff_mem_spectrum.mp e)
  apply mul_left_cancel₀ (pow_ne_zero (q^a) nz)
  rw [← pow_add,Nat.add_sub_of_le (pow_le_pow_right₀ b.le l.le),mul_one,w]

end Inertia

end CatLib.Frobenius.External.Companion
