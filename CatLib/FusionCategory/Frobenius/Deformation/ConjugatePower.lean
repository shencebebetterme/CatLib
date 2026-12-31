/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:45:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.BinaryImage
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Conjugacy to a proper power in positive characteristic

An expanding power permutes the eigenvalues. They are roots of unity,
and a further power of the characteristic kills every nilpotent part.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}

open Polynomial
variable {M U : Matrix D D K} {q ℓ : ℕ} [IsAlgClosed K]

theorem spectral_torsion (u : IsUnit M) (p : 1 < q) (e : M.charpoly = (M^q).charpoly)
    {z : K} (t : z ∈ spectrum K M) : IsOfFinOrder z := by
  have nz : z ≠ 0 := fun v => spectrum.zero_notMem K u (v ▸ t)
  have v (n : ℕ) : z ^ q^n ∈ M.charpoly.roots := by
    induction n with
    | zero =>
      rw [pow_zero,pow_one,mem_roots (Matrix.charpoly_monic _).ne_zero]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp t
    | succ n ih =>
      rw [pow_succ,pow_mul,mem_roots (Matrix.charpoly_monic _).ne_zero,e,
        ← Matrix.mem_spectrum_iff_isRoot_charpoly,spectrum.map_pow_of_pos _ (by omega)]
      exact mem_image_of_mem _ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((mem_roots (Matrix.charpoly_monic _).ne_zero).mp ih))
  obtain ⟨a,b,l,h⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => z ^ q^n) (fun n => Multiset.mem_toFinset.mpr (v n))
    M.charpoly.roots.toFinset.finite_toSet
  have w : q^a < q^b := pow_lt_pow_right₀ p l
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨q^b-q^a,Nat.sub_pos_of_lt w,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (q^a) nz)
  rw [← pow_add,Nat.add_sub_of_le w.le,mul_one,h]

theorem nilpotent_sub_one_of_torsion (h : ∀ z ∈ spectrum K M, IsOfFinOrder z) :
    ∃ n : ℕ, 0 < n ∧ IsNilpotent (M ^ n - 1) := by
  let S := M.charpoly.roots.toFinset
  have a (z : S) : ∃ n : ℕ, 0 < n ∧ z.val ^ n = 1 :=
    isOfFinOrder_iff_pow_eq_one.mp (h z.val (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((mem_roots (Matrix.charpoly_monic _).ne_zero).mp (Multiset.mem_toFinset.mp z.property))))
  choose d pos w using a
  let n := ∏ z : S, d z
  have f (z) (hz : z ∈ M.charpoly.roots) : X - C z ∣ (X ^ n - 1 : Polynomial K) := by
    let t : S := ⟨z,Multiset.mem_toFinset.mpr hz⟩
    obtain ⟨k,m⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ t)
    have l : z ^ n = 1 := by
      change t.val ^ n = 1
      rw [show n = d t * k from m,pow_mul,w,one_pow]
    exact dvd_iff_isRoot.mpr (by simp [IsRoot,l])
  have a := Multiset.prod_dvd_prod_of_dvd (fun z => X-C z)
    (fun _ => (X ^ n - 1 : Polynomial K)) f
  rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic M),
    Multiset.map_const',Multiset.prod_replicate] at a
  have l := map_dvd (aeval M) a
  rw [Matrix.aeval_self_charpoly,zero_dvd_iff,map_pow,map_sub,map_pow,aeval_X,map_one] at l
  exact ⟨n,Finset.prod_pos (fun _ _ => pos _),_,l⟩

variable [Fact ℓ.Prime] [CharP K ℓ]

include ℓ in
theorem conjugate_power (u : IsUnit M) (w : IsUnit U) (p : 1 < q) (e : U * M = M^q * U) :
    IsOfFinOrder M := by
  cases isEmpty_or_nonempty D with
  | inl => exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,Subsingleton.elim _ _⟩
  | inr =>
    have := CharP.of_ringHom_of_ne_zero (algebraMap K (Matrix D D K)) ℓ
      (Fact.out : ℓ.Prime).ne_zero
    obtain ⟨v,rfl⟩ := w
    have eq := Matrix.charpoly_mul_comm (↑v⁻¹ : Matrix D D K) (v.val * M)
    rw [← mul_assoc,Units.inv_mul,one_mul,e,mul_assoc,Units.mul_inv,mul_one] at eq
    obtain ⟨n,b,r,t⟩ := nilpotent_sub_one_of_torsion (M := M)
      (fun _ h => spectral_torsion u p eq h)
    have c := pow_eq_zero_of_le (Nat.lt_pow_self (n := r) (Fact.out : ℓ.Prime).one_lt).le t
    rw [sub_pow_char_pow_of_commute ℓ r (Commute.one_right _),one_pow,sub_eq_zero,← pow_mul] at c
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,Nat.mul_pos b (pow_pos (Fact.out : ℓ.Prime).pos _),c⟩

end CatLib.Frobenius.Deformation
