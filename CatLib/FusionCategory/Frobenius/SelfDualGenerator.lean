/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SelfDualReduction
public import CatLib.FusionCategory.Frobenius.FourTwistIntegral

/-! # The residual self-dual generator problem

The generator must carry at least four distinct central twists. Its
universal grading is trivial or of order two. Both restrictions hold
alongside the terminal orbit and central restriction obstructions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Tower LocalChain
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- It suffices to handle self-dual generators with at least four twists. -/
def SelfDualGeneratorTest : Prop :=
  ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (x : SimpleClass C), IsTensorGenerator x.rep →
    Nonempty (x.rep ≅ x.repᘁ) →
    (Nat.card (fusionUniversalGradingGroup ℂ C) = 1 ∨ Nat.card (fusionUniversalGradingGroup ℂ C) = 2) →
    4 ≤ (spectrum p hs x).card → FourTest p hs x →
    ((∀ f : 𝟙_ C ⟶ tensorPowerObject (x.repᘁ : C) 3, f = 0) →
      (spectrum p hs x).card = 4 →
      IsIntegralFusion (C := C) ℂ ∧ ∀ z ∈ spectrum p hs x, z ^ 4 = 1) →
    CenterCase p hs x

theorem divisibility_of_selfDual_generator_test (test : SelfDualGeneratorTest)
    (C : Type*) [Category* C] [FusionCategory ℂ C] : Divisibility C := by
  apply divisibility_of_selfDual_spherical _ C
  intro E _ _ _ p hs s X _ u self
  apply of_generated_representative s X u
  intro _ x gen iso
  let A := (Local.generated X).Category
  let := fusionCategory_center ℂ A
  let := SimpleClass.fintype ℂ (Center A)
  let F := (Local.generated X).property.ι
  have hp : (p.restrict F).IsSpherical := hs.restrict F
  let a : F.obj x.rep ≅ X := iso.some
  let e : x.rep ≅ x.repᘁ := F.preimageIso (a ≪≫ self.some ≪≫ dualIso a ≪≫
    PivotalTransport.dualComparison F x.rep)
  have card := IsTensorGenerator.card_of_selfDual ℂ gen e.symm
  apply of_center_case _ hp x gen
  intro degree br rank nil n hn pair V obs center mixed different
  have twists := (center.twists x obs.outside).2 ⟨e⟩
  by_contra fail
  have missing : ¬ IsIntegral ℤ ((∑ j : SimpleClass A, pivotalDimension ℂ (p.restrict F) j.rep ^ 2) /
      pivotalDimension ℂ (p.restrict F) x.rep) := by
    intro h
    apply fail
    rw [intrinsic_eq_spherical _ _ hp,squaredNorm_eq_pivotal_sq _ hp,← div_pow]
    exact h.pow 2
  exact fail (test A _ hp x gen ⟨e⟩ card twists (four_test_of_failure _ hp x e missing)
    (fun none count => integral_four_of_no_cubic _ hp x e gen none count missing)
    degree br rank nil n hn pair V obs center mixed different)

theorem selfDual_generator_test_iff : SelfDualGeneratorTest ↔
    ∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], Divisibility C := by
  refine ⟨fun h C _ _ => divisibility_of_selfDual_generator_test h C,?_⟩
  intro all C _ _ _ _ _ p hs x gen _ _ _ _ _
  exact (center_generator_test_iff.mpr all) C p hs x gen

end CatLib.Frobenius
