/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:05:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.Continuity

/-! # Prime exclusions uniform over a deformation

The congruence kernel is pro-ℓ. For a prime away from ℓ and the residual
image order, a geometric sum cancels each approximate torsion relation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
open IsLocalRing External.Companion Filter Topology
variable {H : Type} [Group H] [TopologicalSpace H] [IsLocalRing R] {L : MRep H D R}
    {B : MRep G D R}
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {φ : TestPoint R ℓ}
variable {p : ℕ}
open External.Companion.Weights

theorem unit_of_residue {M : Matrix D D R} (u : IsUnit ((residue R).mapMatrix M)) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det] at u
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ((residue_ne_zero_iff_isUnit _).mp u.ne_zero)

theorem cancel_power {M : Matrix D D R} (z : (residue R).mapMatrix M = 1)
    {m : ℕ} (v : (m : ResidueField R) ≠ 0) (f : R →+* S)
    (e : (f.mapMatrix M) ^ m = 1) : f.mapMatrix M = 1 := by
  have u : IsUnit (∑ i ∈ Finset.range m, M ^ i) := by
    apply unit_of_residue
    simp only [map_sum,map_pow,z,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    rw [← map_natCast (Matrix.scalar D : ResidueField R →+* Matrix D D (ResidueField R))]
    exact (isUnit_iff_ne_zero.mpr v).map _
  apply sub_eq_zero.mp
  apply (u.map f.mapMatrix).mul_right_inj.mp
  rw [mul_zero,← map_one f.mapMatrix,← map_sub,← map_mul,geom_sum_mul,map_sub,map_pow,e,
    map_one,sub_self]

abbrev reductionHom (L : MRep H D R) := (scalar (residue R) L).toHomUnits

theorem Adic.residual_continuous [TopologicalSpace (Matrix D D (ResidueField R))ˣ]
    (a : Adic L) : Continuous (reductionHom L) := by
  apply IsLocallyConstant.continuous
  apply ((IsLocallyConstant.tfae (reductionHom L)).out 1 2).mpr
  exact fun x => (a.residual x).mono fun y t => Units.ext t

structure Excluded (D R : Type) [Fintype D] [DecidableEq D] [CommRing R] [IsLocalRing R]
    (ℓ p : ℕ) : Prop where
  prime : p.Prime
  away : ℓ ≠ p
  large : Nat.card (Matrix D D (ResidueField R))ˣ < p

theorem Adic.primary [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R] (a : Adic L) (u : Excluded D R ℓ p)
    {x : H} (t : Primary p x) : L x = 1 := by
  have e : (residue R).mapMatrix (L x) = 1 := by
    have h : IsOpen ((reductionHom L).ker : Set H) := by
      apply isOpen_iff_mem_nhds.mpr
      intro g m
      exact (a.residual g).mono fun y v => MonoidHom.mem_ker.mpr
        ((Units.ext v : reductionHom L y = reductionHom L g).trans (MonoidHom.mem_ker.mp m))
    exact congrArg Units.val (Primary.trivial u.prime (reductionHom L) h
      (Nat.not_dvd_of_pos_of_lt Nat.card_pos u.large) t)
  have ne := (Fact.out : ℓ.Prime)
  have k : ¬ ℓ ∣ p := fun d => ((Nat.dvd_prime u.prime).mp d).elim ne.ne_one u.away
  apply all_matrices
  intro n
  obtain ⟨j,r⟩ := (t.eventually (a n 1)).exists
  rw [map_one,map_pow] at r
  rw [map_one]
  apply cancel_power e (m := p ^ j) _ (level R n) r
  rw [Ne,CharP.cast_eq_zero_iff (ResidueField R) ℓ]
  exact fun d => k (ne.dvd_of_dvd_pow d)


theorem Adic.avoids [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] [T2Space H] (a : Adic L) (u : Excluded D R ℓ p)
    (κ : ℂ ≃+* PadicAlgCl ℓ) (φ : TestPoint R ℓ) :
    Avoids κ p (atPlace κ φ L) := by
  refine avoids_of_primary u.prime (a.place κ φ) (fun g h => ?_)
  exact (congrArg (fun M => LinearMap.toMatrixAlgEquiv'.symm
    ((φ.complex κ).mapMatrix M)) (a.primary u h)).trans (by rw [map_one,map_one])
end CatLib.Frobenius.Deformation
