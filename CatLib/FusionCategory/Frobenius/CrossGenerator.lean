/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:01:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossObstruction
public import CatLib.FusionCategory.Frobenius.MovingNorm
public import CatLib.FusionCategory.Frobenius.CubicExclusion
public import CatLib.FusionCategory.Frobenius.ActorSupport
public import CatLib.FusionCategory.Frobenius.IrrationalActor
public import CatLib.FusionCategory.Frobenius.GramPeriod
public import CatLib.FusionCategory.Frobenius.WitnessGenerator

/-! # Reducing Theorem 1.1 to generators with simultaneous orbit constraints

The cubic reduction requires three rationally inequivalent intrinsic
squared norms in every orbit, and removes all weakly integral categories.
The first support and prime govern both the ordinary fusion and central
row divisor tests for the spherical character, including the column
cancellations and Frobenius constraints on all three-label orbits. The second support comes from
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
    7 ≤ Fintype.card (SimpleClass C) →
    (∀ n i, ∃ j ∈ piece C n i, ∃ k ∈ piece C n i,
      normSeparated j i ∧ normSeparated k i ∧ normSeparated j k) →
    (∀ n, 4 ≤ (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card) →
    (∀ n, 3 * orbitCount C n + 1 ≤ Fintype.card (SimpleClass C)) →
    ∀ V l, x ∉ V → V ⊆ bad C x → JointObstruction p hs V l → PrimeOrbit.TripleTest V l →
    PrimeOrbit.ActionTest p V l →
    (∀ n u, u ∉ V → (Finset.univ.filter (· ∈ piece C (n+1) u)).card ≤ 3 →
      ∀ a b : SimpleClass C, ¬ PrimeOrbit.CubicPair a b) →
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

theorem movingNormTest_of_cross (test : CrossGeneratorTest) : MovingNormTest := by
  intro z irr C _ _ _ _ _ p hs x norm gen sd two _ stages _ _ _ _ _ neg even spectrum deg br nil
  have moving : DyadicMotion (squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x)) := norm.symm ▸ irr
  have nonnat := moving.nonnatural
  have motion := moving
  rw [norm_eq C] at motion
  have bound := fun n => triple_rank motion n (stages n)
  have nw := nonweak_of_norm x nonnat
  have many := spectrum.resolve_left (fun f => nw (IsIntegralFusion.isWeaklyIntegral ℂ f.2.1))
  by_contra fail
  obtain ⟨V,l,out,joint,rows,field,Q,k⟩ := Residue.projected_joint p hs (simpleDoubleDualIso ℂ) x fail
  obtain ⟨W,sub,q,ob⟩ := cross_of_failure (simpleDoubleDualIso ℂ) x gen sd.some two fail
  exact fail (test C p hs x gen moving nonnat nw (Perron.irrational_actor nw) sd two
    (rank_seven two bound) (orbit_triples motion) stages bound V l out (k.separates x out) joint
    (PrimeOrbit.Test.triples p hs joint.prime motion)
    (PrimeOrbit.Test.actions p hs joint.prime motion two) (by
      intro n u miss small a b
      obtain ⟨y,z,h,_⟩ := PrimeOrbit.triple_of_motion motion small
      exact PrimeOrbit.Test.no_cubic p hs joint.prime motion two miss h) field
    (joint.prime.actor_support field (Set.Subset.refl _) (Set.Subset.refl _))
    (joint.prime.projected_degrees field (Set.Subset.refl _) (Set.Subset.refl _))
    (fun _ cert => joint.prime.actor_certificate field k out cert) rows
    (rows.missing_four p hs joint.prime x out sd.some)
    (fun _ hz => witness_neg p hs x gen two joint.prime.prime hz) neg even many deg br nil W q sub ob)

theorem nonNaturalNormTest_of_cross (test : CrossGeneratorTest) : NonNaturalNormTest :=
  nonNaturalNormTest_iff.mpr (movingNormTest_iff.mp (movingNormTest_of_cross test))

theorem divisibility_of_cross (test : CrossGeneratorTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C :=
  divisibility_of_movingNormTest (movingNormTest_of_cross test) C

theorem degree_two_of_cross (test : CrossGeneratorTest) : DegreeTwoGeneratorTest :=
  degree_two_generator_test_iff.mpr (fun C _ _ => divisibility_of_cross test C)

theorem cross_generator_test_iff : CrossGeneratorTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C := by
  refine ⟨fun h C _ _ => divisibility_of_cross h C,?_⟩
  intro all C _ _ _ _ _ p hs x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact all C (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x)

end CatLib.Frobenius
