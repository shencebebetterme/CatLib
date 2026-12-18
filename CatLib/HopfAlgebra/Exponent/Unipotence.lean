/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:29:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Eigenvalues

/-! # A uniform unipotent power of the Drinfeld element -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
attribute [local instance] dualCopHopfAlgebra
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => reconstructed k H
local notation "q" => quasitriangular k H
local notation "U" => Units.val (QuasitriangularStructure.drinfeldUnit (q))
local notation "T" => Units.val (canonical k H)

open Module
local notation "Z" => Units.val (QuasitriangularStructure.centralDrinfeldUnit (q))
local notation "N" => finrank k H
set_option maxHeartbeats 800000

open Polynomial in
/-- A power killing the eigenvalues modulo one gives a unipotent operator. -/
theorem nilpotent_of_eigenvalues {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : End K V) (n : ℕ)
    (h : ∀ a, f.HasEigenvalue a → a ^ n = 1) :
    (f ^ n - 1) ^ finrank K V = 0 := by
  have aux (s : Multiset K) (hs : ∀ a ∈ s, f.HasEigenvalue a) :
      (s.map (X - C ·)).prod ∣ (X ^ n - 1 : K[X]) ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ']
      refine mul_dvd_mul (dvd_iff_isRoot.mpr ?_) (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      simp [IsRoot,h a (hs a (Multiset.mem_cons_self ..))]
  have s := IsAlgClosed.splits f.charpoly
  have d := aux f.charpoly.roots fun a ha =>
    (End.hasEigenvalue_iff_isRoot_charpoly ..).mpr ((mem_roots f.charpoly_monic.ne_zero).mp ha)
  rw [← s.eq_prod_roots_of_monic f.charpoly_monic, ← s.natDegree_eq_card_roots,
    LinearMap.charpoly_natDegree] at d
  obtain ⟨p,hp⟩ := d
  simpa [LinearMap.aeval_self_charpoly] using congrArg (aeval f) hp

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (π : reconstructed k H →ₐ[k] End k V)

/-- This estimate also works without a splitting hypothesis, for any
eigenvalue defined over the base field. -/
theorem eigenvalue_power {r : k} (e : (π (Z)).HasEigenvalue r) :
    r ^ ((N)^2 * Nat.factorial (finrank k V)) = 1 := by
  let W := (π (Z)).eigenspace r
  have stable (a : B) (x : V) (hx : x ∈ W) : π a x ∈ W := by
    rw [End.mem_eigenspace_iff] at hx ⊢
    exact (DFunLike.congr_fun (((q).centralDrinfeldUnit_commutes a).map π).eq x).trans
      (by rw [End.mul_apply,hx,map_smul])
  let σ : B →ₐ[k] End k W := {
    toFun a := (π a).restrict (stable a)
    map_one' := by ext x; simp
    map_zero' := by ext x; simp
    map_mul' a b := by ext x; simp
    map_add' a b := by ext x; simp
    commutes' a := by ext x; simp [Algebra.algebraMap_eq_smul_one] }
  have sc : σ (Z) = r • (1 : End k W) :=
    LinearMap.ext fun x => Subtype.ext (End.mem_eigenspace_iff.mp x.property)
  have d := central_det k H σ
  rw [sc,LinearMap.det_smul, map_one,mul_one,← pow_mul,mul_comm,pow_mul] at d
  rw [pow_mul, ← orderOf_dvd_iff_pow_eq_one]
  exact (orderOf_dvd_iff_pow_eq_one.mpr d).trans
    (Nat.dvd_factorial (finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr e)) W.finrank_le)

/-- A common exponent bound for the semisimple part. -/
def bound : ℕ := 2 * ((N)^2 * Nat.factorial ((N)^2))

theorem bound_pos : 0 < bound k H := by
  have : Nontrivial H := ⟨0,1,fun h => zero_ne_one (α := k)
    (by simpa using congrArg (Bialgebra.counitAlgHom k H) h)⟩
  have := finrank_pos (R := k) (M := H)
  unfold bound
  positivity

theorem unipotent_split [IsAlgClosed k] : ((U) ^ bound k H - 1) ^ ((N)^2) = 0 := by
  let L := Algebra.lmul k (B)
  have h := nilpotent_of_eigenvalues (L (Z)) _ (fun _ e => eigenvalue_power k H L e)
  rw [finrank_reconstructed,← map_pow,← map_one L,← map_sub,← map_pow] at h
  have eq : (Z) ^ ((N)^2 * Nat.factorial ((N)^2)) = (U) ^ bound k H := by
    rw [show (N)^2 * Nat.factorial ((N)^2) = (N) * ((N) * Nat.factorial ((N)^2)) by ring,
      pow_mul,central_power,← pow_mul, bound]
    congr 1
    ring
  rw [eq] at h
  simpa [L] using DFunLike.congr_fun h 1

end CatLib.HopfExponent
