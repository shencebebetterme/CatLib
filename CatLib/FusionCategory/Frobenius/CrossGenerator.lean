/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:01:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossObstruction
public import CatLib.FusionCategory.Frobenius.SixOrbit
public import CatLib.FusionCategory.Frobenius.SixMixing
public import CatLib.FusionCategory.Frobenius.OrbitGoldenSplit
public import CatLib.FusionCategory.Frobenius.CentralTest
public import CatLib.FusionCategory.Frobenius.ActorRestrictions
public import CatLib.FusionCategory.Frobenius.CubicExclusion
public import CatLib.FusionCategory.Frobenius.ActorSupport
public import CatLib.FusionCategory.Frobenius.IrrationalActor
public import CatLib.FusionCategory.Frobenius.GramPeriod
public import CatLib.FusionCategory.Frobenius.WitnessGenerator

/-! # Reducing Theorem 1.1 to generators with simultaneous orbit constraints

The combined Fibonacci and cubic reduction forces at least six
rationally independent dimensions in every orbit. Either one automorphism
recovers all FP squares and the missing labels generate a proper ideal
in the FP dimension order, or every orbit has room for both sets of
conjugate characters and the rank is at least twenty-four. On orbits with
full span a nonzero minor gives finitely many candidate primes.
Each missing squared norm must also fail the polynomial divisibility
test at that prime for every monic annihilator with nonzero constant.
This persists on dependent orbits whenever the diagonal trace numerator
is prime to the obstruction. Missing d-number norms force divisibility
in the integral span beyond what the orbit index can absorb.
On an orbit where every missing squared norm is a d-number,
the survivors span the entire dimension space.
Without any d-number hypothesis, all missing-by-missing coefficient
sums lie in the square of the same contracted prime at each stage.
Their norms are divisible by the fourth power of the rational prime
whenever the Fibonacci polynomial has no root in the prime field.
If only one prime lies above it in the global FP dimension field,
the survivors span every positive-stage orbit. An orbit meeting the
missing labels then has at least two more labels than the field degree.
On a full orbit meeting the missing labels, two distinct primes
must agree on the field of the Fibonacci dimension.
The same ambient prime now tests every intermediate field. If a
surviving span is deficient, an automorphism moving that prime
produces a crossing constituent of an induced unit at every stage.
On short orbits the central Galois units alone give a branching test.
One prime and support must work simultaneously for all such orbits,
the projected rows and the center. The Fibonacci involution pairs
the labels of each orbit and preserves both supports. If at most four
surviving columns are pairwise distinct, some stage product from the
missing input must repeat a surviving constituent. On full orbits
of twice prime size, one Galois automorphism detects every actor
crossing between Fibonacci pairs. On six such labels each crossing
actor has a repeated constituent and FP dimension above 19/8, with
a common prime restriction on its determinant. The second support comes from
the signed intrinsic dimensions. No equality of the two finite quotients
or their residue characteristics is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower LocalChain
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem nonweak_of_norm {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (x : SimpleClass C)
    (out : ∀ n : ℕ, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x) ≠ n) :
    ¬ IsWeaklyIntegralFusion (C := C) ℂ := by
  intro weak
  obtain ⟨n,_,e⟩ := weak.simple_fpDim_sqrt ℂ x.rep
  apply out n
  rw [squaredNorm_eq_fpDim_sq (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak),
    e,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg n),Complex.ofReal_natCast]

local notation "φ" => (fusionFPDim ℂ Fibonacci.tauLine : ℂ)

def CrossGeneratorTest : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C), IsTensorGenerator x.rep →
    DyadicMotion (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x)) →
    (∀ n : ℕ, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x) ≠ n) →
    ¬ IsWeaklyIntegralFusion (C := C) ℂ →
    (∀ n, ∃ a ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries n,
      Irrational (Perron.f a ^ 2) ∧ ∀ i : SimpleClass C, ∃ j ∈ piece C n i,
        (fusionBasedRingData (C := C) ℂ).Occurs a i j ∧ Irrational (Perron.f j / Perron.f i)) →
    Nonempty (x.rep ≅ x.repᘁ) → Nat.card (fusionUniversalGradingGroup ℂ C) = 2 →
    12 ≤ Fintype.card (SimpleClass C) →
    DeligneExchange.Persistent (φ^2) x →
    (∀ n i, ∃ j ∈ piece C n i, ∃ k ∈ piece C n i,
      normSeparated j i ∧ normSeparated k i ∧ normSeparated j k) →
    (∀ n u, 6 ≤ Module.finrank ℚ (orbitSpan (C := C) n u)) →
    (∀ n u, Module.finrank ℚ (orbitSpan (C := C) n u) ≤ (PrimeOrbit.actionTable n u).rank) →
    (∀ n, 6 * orbitCount C n ≤ Fintype.card (SimpleClass C)) →
    ∀ V l, x ∉ V → V ⊆ bad C x → JointObstruction p hs V l →
    DeligneExchange.PairedTest V l → OrbitDegree.Restrictions V → OrbitDegree.ActorMinors V l →
    OrbitDegree.PerronObstruction V →
    OrbitDegree.IdealTest (simpleDoubleDualIso ℂ) V l → OrbitDegree.GoldenTest V l →
    OrbitDegree.PlaceTest (simpleDoubleDualIso ℂ) V l → OrbitDegree.RelativeTest V l →
    OrbitDegree.CentralTest p x V l →
    (∀ n u, u ∉ V → (PrimeOrbit.survivors V n u).card ≤ 4 →
      DeligneExchange.FibonacciLoop.DistinctColumns V n u →
      ∃ b ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1),
        ∃ j ∈ V, 2 ≤ PrimeOrbit.product b u j) →
    (∀ n u, u ∉ V → (Finset.univ.filter (· ∈ piece C (n+1) u)).card ≤
      Module.finrank ℚ (orbitSpan (n+1) u) →
      ∃ m : ℤ, m ≠ 0 ∧ PrimeOrbit.Minor u m ∧ (l : ℤ) ∣ m) →
    Residue.ProjectedField V l → (∃ A, PrimeOrbit.ActorSupport V V A l) →
    PrimeOrbit.DegreeSequence V l (PrimeOrbit.ProjectedIdeal V V) →
    (∀ m, PrimeOrbit.ActorCertificate (simpleDoubleDualIso ℂ) x m → (l : ℤ) ∣ m) →
    RelationDivisorTest p V l →
    4 ≤ (witnessSpectrum p hs V l (PrimeOrbit.single x)).card →
    (∀ z ∈ witnessSpectrum p hs V l (PrimeOrbit.single x),
      -z ∈ witnessSpectrum p hs V l (PrimeOrbit.single x)) →
    (∀ z ∈ spectrum p hs x, -z ∈ spectrum p hs x) → Even (spectrum p hs x).card →
    6 ≤ (spectrum p hs x).card →
    Subgroup.zpowers ((fusionUniversalGrading ℂ C).degree x) = ⊤ →
    ¬ Nonempty (BraidedCategory C) → ¬ NilpotentSide x.rep →
    ∀ W q, W ⊆ bad C x → CrossObstruction x W q →
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))

theorem fibonacciTest_of_cross (test : CrossGeneratorTest) : DeligneExchange.FibonacciTest := by
  intro z irr C _ _ _ _ _ p hs x path tail norm gen sd two _ _ _ _ _ _ _ neg even spectrum deg br nil
  have moving : DyadicMotion (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x)) := norm.symm ▸ irr
  have nonnat := moving.nonnatural
  have motion := moving
  rw [norm_eq C] at motion
  obtain ⟨a,loop⟩ := tail.exists
  have span := six_in_span motion path sd
  have bound := six_rank span
  have nw := nonweak_of_norm x nonnat
  have many := spectrum.resolve_left (fun f => nw (IsIntegralFusion.isWeaklyIntegral ℂ f.2.1))
  by_contra fail
  obtain ⟨V,l,out,joint,rows,field,res,⟨_,scalar⟩,Q,k⟩ :=
    Residue.projected_joint_with_scalar p hs (simpleDoubleDualIso ℂ) x fail
  obtain ⟨W,sub,q,ob⟩ := cross_of_failure (simpleDoubleDualIso ℂ) x gen sd.some two fail
  exact fail (test C p hs x gen moving nonnat nw (Perron.irrational_actor nw) sd two
    (rank_twelve two bound) path (orbit_triples motion) span (PrimeOrbit.span_le_action p hs)
    bound V l out (k.separates x out) joint
    (DeligneExchange.paired_test p hs span joint.prime loop)
    (OrbitDegree.restrictions p hs loop motion k joint.prime)
    (OrbitDegree.actor_minors p hs motion two joint.prime k res)
    (OrbitDegree.perron_obstruction p hs k two span)
    (OrbitDegree.ideal_test scalar joint.prime.prime)
    (OrbitDegree.golden_test p hs loop scalar joint.prime.prime)
    (OrbitDegree.place_test p hs loop scalar joint.prime)
    (OrbitDegree.relative_test p hs scalar joint.prime.prime)
    (OrbitDegree.central_test p hs scalar joint.prime (k.separates x out))
    (fun _ _ miss size distinct => loop.repeated_of_distinct joint.prime miss distinct size) (by
      intro n u miss full
      obtain ⟨m,ne,cert⟩ := PrimeOrbit.full_span_minor p hs n u full
      exact ⟨m,ne,cert,joint.prime.dvd_minor miss cert⟩) field
    (joint.prime.actor_support field (Set.Subset.refl _) (Set.Subset.refl _))
    (joint.prime.projected_degrees field (Set.Subset.refl _) (Set.Subset.refl _))
    (fun _ cert => joint.prime.actor_certificate field k out cert) rows
    (rows.missing_four p hs joint.prime x out sd.some)
    (fun _ hz => witness_neg p hs x gen two joint.prime.prime hz) neg even many deg br nil W q sub ob)

theorem movingNormTest_of_cross (test : CrossGeneratorTest) : MovingNormTest :=
  movingNormTest_iff.mpr (fun C _ _ =>
    DeligneExchange.divisibility_of_fibonacci (fibonacciTest_of_cross test) C)

theorem nonNaturalNormTest_of_cross (test : CrossGeneratorTest) : NonNaturalNormTest :=
  nonNaturalNormTest_iff.mpr (movingNormTest_iff.mp (movingNormTest_of_cross test))

theorem divisibility_of_cross (test : CrossGeneratorTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  DeligneExchange.divisibility_of_fibonacci (fibonacciTest_of_cross test) C

theorem degree_two_of_cross (test : CrossGeneratorTest) : DegreeTwoGeneratorTest :=
  degree_two_generator_test_iff.mpr (fun C _ _ => divisibility_of_cross test C)

theorem cross_generator_test_iff : CrossGeneratorTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C := by
  refine ⟨fun h C _ _ => divisibility_of_cross h C,?_⟩
  intro all C _ _ _ _ _ p hs x
  intros
  exact all C (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x)

end CatLib.Frobenius
