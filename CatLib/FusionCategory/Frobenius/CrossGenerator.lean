/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:01:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossObstruction
public import CatLib.FusionCategory.Frobenius.DegreeTwoGenerator
public import CatLib.FusionCategory.Frobenius.GramPeriod
public import CatLib.FusionCategory.Frobenius.WitnessGenerator

/-! # Reducing Theorem 1.1 to generators with simultaneous orbit constraints

The first support and prime govern both the ordinary fusion and central
row divisor tests for the spherical character. The second support comes from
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

def CrossGeneratorTest : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C), IsTensorGenerator x.rep →
    Nonempty (x.rep ≅ x.repᘁ) → Nat.card (fusionUniversalGradingGroup ℂ C) = 2 →
    6 ≤ Fintype.card (SimpleClass C) →
    (∀ n, 4 ≤ (Finset.univ.filter (· ∈ piece C n (fusionUnitClass ℂ))).card) →
    (∀ n, orbitCount C n + 4 ≤ Fintype.card (SimpleClass C)) →
    ∀ V l, x ∉ V → JointObstruction p hs V l → RelationDivisorTest p V l →
    4 ≤ (witnessSpectrum p hs V l (PrimeOrbit.single x)).card →
    (∀ z ∈ witnessSpectrum p hs V l (PrimeOrbit.single x),
      -z ∈ witnessSpectrum p hs V l (PrimeOrbit.single x)) →
    (∀ z ∈ spectrum p hs x, -z ∈ spectrum p hs x) → Even (spectrum p hs x).card →
    (((spectrum p hs x).card = 4 ∧
      witnessSpectrum p hs V l (PrimeOrbit.single x) = spectrum p hs x ∧
      IsIntegralFusion (C := C) ℂ ∧
      ∀ z ∈ spectrum p hs x, z ^ 4 = 1) ∨ 6 ≤ (spectrum p hs x).card) →
    Subgroup.zpowers ((fusionUniversalGrading ℂ C).degree x) = ⊤ →
    ¬ Nonempty (BraidedCategory C) → ¬ NilpotentSide x.rep →
    ∀ W q, W ⊆ bad C x → CrossObstruction x W q →
    IsIntegral ℤ (categoricalDimOfIso ℂ (simpleDoubleDualIso (C := C) ℂ) ^ 2 /
      squaredNormOfIso ℂ (simpleDoubleDualIso ℂ x))

theorem degree_two_of_cross (test : CrossGeneratorTest) : DegreeTwoGeneratorTest := by
  intro C _ _ _ _ _ p hs x gen sd two rank stages size _ _ _ _ neg even spectrum deg br nil
  by_contra fail
  obtain ⟨V,l,out,joint,rows⟩ := Residue.relation_joint p hs (simpleDoubleDualIso ℂ) x fail
  obtain ⟨W,sub,q,ob⟩ := cross_of_failure (simpleDoubleDualIso ℂ) x gen sd.some two fail
  refine fail (test C p hs x gen sd two rank stages size V l out joint rows
    (rows.missing_four p hs joint.prime x out sd.some)
    (fun _ hz => witness_neg p hs x gen two joint.prime.prime hz) neg even ?_ deg br nil W q sub ob)
  rcases spectrum with ⟨four,rest⟩|many
  · exact .inl ⟨four,rows.exhausts_four p hs joint.prime x out sd.some four,rest⟩
  exact .inr many

theorem cross_generator_test_iff : CrossGeneratorTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C := by
  refine ⟨fun h => degree_two_generator_test_iff.mp (degree_two_of_cross h),?_⟩
  intro all C _ _ _ _ _ p hs x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact all C (simpleDoubleDualIso ℂ) x.rep (simpleDoubleDualIso ℂ x)

end CatLib.Frobenius
