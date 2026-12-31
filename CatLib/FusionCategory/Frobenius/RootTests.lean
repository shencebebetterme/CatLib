/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:10:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootPieces

/-! # Combining the mixed characteristic tests on a pivot chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}

variable (f : Flag k (values (units h hn)) i n) (val : ∀ b, (a b).val = form z b)
    (root : y ^ m = ratios f.pivot z)
    (nz : (n : ResidueField V) ≠ 0)
    (pos : 0 < m) (ind : AlgebraicIndependent ℂ z) (gal : Over ρ (fixedField ℂ z))


omit [Algebra ℂ N] in
theorem distinct_sub (u : Distinct ρ W) (H : Subgroup G) : Distinct (ρ.comp H.subtype) W :=
  fun g t => Subtype.ext (u g.val fun x h =>
    t x (bounded_iff.mpr fun a => bounded_iff.mp h a.val))

theorem nonzero_nat (hn : (n:k) ≠ 0) : (n:ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr fun e => hn (by rw [e,Nat.cast_zero])

include ind root gal in
theorem root_over [Finite G] :
    Over (ρ.comp (keeps ρ y).subtype) (fixedField ℂ y) := by
  apply gal.parameters
  rw [fixedField,← (spanning h hn f).field ind (nonzero_nat hn),← root]
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨j,rfl⟩
  exact pow_mem (show y j ∈ fixedField ℂ y from
    IntermediateField.subset_adjoin _ _ (mem_range_self j)) m

include ind root val nz pos gal in
theorem root_tests [Finite G]
    (r : Gauss V W z) (v : Distinct ρ W)
    (hor : ∀ j, ∃ U, Divisor y (X j : MvPolynomial (Fin n) ℂ) U ∧
      Distinct (ρ.comp (keeps ρ y).subtype) U)
    (unr : ∀ U : ValuationSubring N, (∀ c, algebraMap ℂ N c ∈ U) →
      (∀ b, U.valuation (form z b) = 1) → Distinct ρ U) :
    ∃ b, Mixed.Tests V y (ρ.comp (keeps ρ y).subtype) (piece V a i y) b W := by
  have g := root_over f root ind gal
  have yind : AlgebraicIndependent ℂ y := roots_independent pos (by
    rw [root]; exact (spanning h hn f).independent_ratios ind (nonzero_nat hn))
  obtain ⟨b,t⟩ := piece_params f val root V yind
  obtain ⟨e,le⟩ := piece_gauss f val root r nz pos
  have unit : W.valuation (atVars V y b) = 1 := by
    obtain ⟨u,d,p⟩ := t.unit
    change W.valuation (eval₂Hom _ _ _) = 1
    rw [← d]
    exact (W.valuation_eq_one_iff (⟨_,le (p.le p.mem)⟩ : W)).mp
      (IsUnit.of_mul_eq_one ⟨_,le p.inv⟩ (Subtype.ext u.val_inv))
  refine ⟨b,g,yind,t,e,unit,distinct_sub v _,fun q pr nd => ?_⟩
  by_cases m : ∃ j, q ∣ X j
  · obtain ⟨j,hj⟩ := m
    have eq := pr.irreducible.associated_of_dvd X_prime.irreducible hj
    obtain ⟨U,d,u⟩ := hor j
    exact ⟨U,⟨pr,d.mem,fun w => (d.small w).trans eq.dvd_iff_dvd_left.symm⟩,u⟩
  obtain ⟨U,d⟩ := divisor_exists yind pr
  have sub : piece V a i y ≤ U.toSubring :=
    parameters_mem t (fun w => by rw [← evaluate_map]; exact d.mem _)
      (by rw [← evaluate_map]; exact d.unit nd)
  have axis (j) : U.valuation (y j) = 1 := by
    rw [← aeval_X (R := ℂ) y j]
    exact d.unit fun dv => m ⟨j,dv⟩
  have sc (c : ℂ) : algebraMap ℂ N c ∈ U := by rw [← aeval_C y c]; exact d.mem _
  exact ⟨U,d,distinct_sub (unr U sc (piece_open f val root sub axis)) _⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
