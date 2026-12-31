/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:01:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TraceFrame
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # A moving framed family has infinite image on the fixed curve
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 710000

open Axes Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable [Group.FG G] {B : MRep G D R}
variable {x : Indices G D → ℂ} {y : Indices G D → R}
open IsLocalRing
variable {C : Criterion G} {ℓ : ℕ} [Fact ℓ.Prime]

theorem trace_torsion {K : Type} [Field K] [IsAlgClosed K] [Algebra (ZMod ℓ) K]
    [Nonempty D] {M : Matrix D D K} (a : IsOfFinOrder M) :
    IsIntegral (ZMod ℓ) M.trace := by
  obtain ⟨n,p,h⟩ := isOfFinOrder_iff_pow_eq_one.mp a
  rw [Matrix.trace_eq_sum_roots_charpoly]
  apply IsIntegral.multiset_sum
  intro z hz
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hz
  have e : z ^ n ∈ spectrum K (M ^ n) := by
    rw [spectrum.map_pow_of_pos M p]
    exact mem_image_of_mem _ hz
  rw [h,spectrum.one_eq,mem_singleton_iff] at e
  exact IsIntegral.of_pow p (e.symm ▸ isIntegral_one)

omit [Group.FG G] in
theorem torsion_of_finite (fin : (range B).Finite) (g : G) : IsOfFinOrder (B g) := by
  have := fin.to_subtype
  let f (n : ℕ) : range B := ⟨B (g ^ n),mem_range_self _⟩
  have r {n m : ℕ} (h : n < m) (e : f n = f m) : IsOfFinOrder (B g) := by
    have u : B (g ^ n) = B (g ^ m) := congrArg Subtype.val e
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨m-n,Nat.sub_pos_of_lt h,?_⟩
    apply ((Group.isUnit (g ^ n)).map B).mul_right_inj.mp
    rw [← map_pow,← map_mul,← pow_add,Nat.add_sub_of_le h.le,mul_one,u]
  obtain ⟨n,m,t,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  exact (lt_or_gt_of_ne t).elim (fun k => r k e) (fun k => r k e.symm)

variable [IsLocalRing R]

theorem Failure.non_torsion (h : Failure C b o ℓ B) {q : Ideal R} [q.IsPrime]
    (u : q < maximalIdeal R) [CharP (R ⧸ q) ℓ] :
    ∃ g, ¬ IsOfFinOrder (scalar (Ideal.Quotient.mk q) B g) := by
  by_contra! t
  have : Nonempty D := ⟨o⟩
  let L := FractionRing (R ⧸ q)
  let K := AlgebraicClosure L
  let e := (algebraMap L K).comp (algebraMap (R ⧸ q) L)
  have j : Injective e :=
    (algebraMap L K).injective.comp (IsFractionRing.injective _ _)
  let π := Ideal.Quotient.mk q
  let f := e.comp π
  have k : RingHom.ker f < maximalIdeal R := by
    rw [show f = e.comp (Ideal.Quotient.mk q) from rfl,RingHom.ker_comp_of_injective _ j,Ideal.mk_ker]
    exact u
  have := CharP.of_ringHom_of_ne_zero e ℓ (Fact.out : ℓ.Prime).ne_zero
  let := ZMod.algebra K ℓ
  have v (g : G) : IsIntegral (ZMod ℓ) (scalar f B g).trace := by
    apply trace_torsion
    obtain ⟨n,p,r⟩ := isOfFinOrder_iff_pow_eq_one.mp (t g)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,by
      change (e.mapMatrix (scalar π B g)) ^ n = _
      rw [← map_pow,r,map_one]⟩
  obtain ⟨T,d,w⟩ := (h.toBased.scalar f).finite_entries (scalar_unit h.unitDisc f) v
  exact h.orbit.varies K f k T d w

theorem Failure.infinite (h : Failure C b o ℓ B) {q : Ideal R} [q.IsPrime]
    (u : q < maximalIdeal R) [CharP (R ⧸ q) ℓ] :
    (range (scalar (Ideal.Quotient.mk q) B)).Infinite := by
  obtain ⟨g,n⟩ := h.non_torsion u
  exact fun fin => n (torsion_of_finite fin g)

end CatLib.Frobenius.Deformation
