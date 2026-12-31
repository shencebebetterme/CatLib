/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:00:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineTaylor
public import CatLib.FusionCategory.Frobenius.FreeSubrings
public import CatLib.FusionCategory.Frobenius.RootDivisors
public import CatLib.FusionCategory.Frobenius.GaussFractions

/-! # Regularity of Taylor coefficients at divisors and the generic residue point -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

namespace Infinitesimal

open Polynomial Affine.Jets
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {q : ℕ}

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {dir : J → k} {h : 0 < q} {τ : N →+* Truncated N q}
open IntermediateField
variable [Finite G] {S : Subring N} {c : J → V}

theorem restricted (s : Stable ρ S) (u : UnramifiedAt ρ S)
    (r : ∀ a, reduce h (τ a) = a)
    (base : ∀ a ∈ S, a ∈ invariants ρ → τ a ∈ jets q S) :
    ∀ a ∈ S, τ a ∈ jets q S := by
  let D := S ⊓ invariants ρ
  let l : D ≤ S := inf_le_left
  let _ := (Subring.inclusion l).toAlgebra
  have := (u.etale s l rfl).2
  intro a m
  exact restrict_etale (A := D) h S.subtype S.subtype_injective τ r
    (fun b => base _ b.property.1 b.property.2) ⟨a,m⟩

namespace Taylor
variable (T : Taylor z dir h τ)

include T in
theorem regular {B : Type} [CommRing B] (j : B →+* N)
    (hz : ∀ i, z i ∈ S) (hd : ∀ i, algebraMap k N (dir i) ∈ S)
    (hc : ∀ x, j x ∈ S) (r : ∀ x, τ (j x) = ct q (j x)) (f : MvPolynomial J B) :
    τ (MvPolynomial.eval₂Hom j z f) ∈ jets q S := by
  induction f using MvPolynomial.induction_on with
  | C b => rw [MvPolynomial.eval₂Hom_C,r]; exact ct_mem (hc _)
  | add x y a b => rw [map_add,map_add]; exact Subring.add_mem _ a b
  | mul_X x i a =>
    rw [map_mul,map_mul,MvPolynomial.eval₂Hom_X',T.vars]
    exact Subring.mul_mem _ a (Subring.add_mem _ (ct_mem (hz i))
      (Subring.mul_mem _ step (Subring.sub_mem _ (ct_mem (hd i)) (ct_mem (hz i)))))

variable (gal : Over ρ (adjoin k (range z))) (d : Distinct ρ W)

include gal

omit [Finite G] in
theorem denominator {b : N} (mem : b ∈ adjoin k (range z)) (v : W.valuation b = 1) :
    b⁻¹ ∈ bounded ρ W :=
  bounded_iff.mpr fun g => by
    rw [map_inv₀,(gal.fixed b).mpr mem,← W.valuation_le_one_iff,map_inv₀,v,inv_one]

include d

include T in
theorem horizontal [Infinite k] {p : MvPolynomial J k} (div : Divisor z p W) :
    ∀ a ∈ bounded ρ W, τ a ∈ jets q (bounded ρ W) := by
  have reg (f : MvPolynomial J k) : MvPolynomial.aeval z f ∈ bounded ρ W :=
    bounded_iff.mpr fun g => by rw [(gal.fixed _).mpr (poly_mem k z f) g]; exact div.mem f
  have m (x : k) : algebraMap k N x ∈ bounded ρ W := by simpa using reg (MvPolynomial.C x)
  have e (f : MvPolynomial J k) : τ (MvPolynomial.aeval z f) ∈ jets q (bounded ρ W) :=
    T.regular (algebraMap k N) (fun i => by simpa using reg (MvPolynomial.X i))
      (fun _ => m _) m T.constants f
  apply restricted bounded_stable (d.free (div.many gal.constants)) T.red
  intro a ma fix
  obtain ⟨f,g,n,eq⟩ := div.fraction ((gal.fixed _).mp fix) (bounded_le ma)
  let b := MvPolynomial.aeval z g
  have ne : b ≠ 0 := W.valuation.ne_zero_iff.mp ((div.unit n).trans_ne one_ne_zero)
  exact divide h (e f) (e g) (denominator gal (poly_mem k z g) (div.unit n))
    (by rw [T.red]; exact mul_inv_cancel₀ ne) (by rw [← map_mul,eq])

theorem vertical [Infinite (IsLocalRing.ResidueField V)] (v : Gauss V W z)
    (a : Taylor z (fun i => (c i).val) h τ) :
    ∀ x ∈ bounded ρ W, τ x ∈ jets q (bounded ρ W) := by
  have reg (f : MvPolynomial J V) : atVars V z f ∈ bounded ρ W :=
    bounded_iff.mpr fun g => by
      rw [← evaluate_map,(gal.fixed _).mpr (poly_mem k z _) g,evaluate_map]; exact v.integral f
  have l (t : V) : scalar V N t ∈ bounded ρ W := by simpa [atVars] using reg (MvPolynomial.C t)
  have e (f : MvPolynomial J V) : τ (atVars V z f) ∈ jets q (bounded ρ W) :=
    a.regular (scalar V N) (fun i => by simpa [atVars] using reg (MvPolynomial.X i))
      (fun i => l (c i)) l (fun t => a.constants t.val) f
  apply restricted bounded_stable (d.free (v.constants gal.constants)) a.red
  intro x mx fix
  obtain ⟨f,g,n,eq⟩ := v.fraction ((gal.fixed _).mp fix) (bounded_le mx)
  have ne := W.valuation.ne_zero_iff.mp (n.trans_ne one_ne_zero)
  exact divide h (e f) (e g) (denominator gal (by rw [← evaluate_map]; exact poly_mem _ _ _) n)
    (by rw [a.red]; exact mul_inv_cancel₀ ne) (by rw [← map_mul,eq])

end Taylor

end Infinitesimal

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
