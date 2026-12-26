/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:52:30 +08:00
-/
import papers.P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility.Main
import papers.P20261216_Burciu_Palcoux_SmallIndices.Main
import CatLib.FusionCategory.Frobenius.PacketFourDetection
import Lean.Util.CollectAxioms

/-! Divisibility client checks and a joint axiom audit of the two paper readers. -/

open CategoryTheory CatLib CatLib.Frobenius CatLib.FusionCenter
open scoped TensorProduct

-- This route has no geometric or pivotal hypotheses for intrinsic divisibility.
section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

example [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C) = 3) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_rank_three rank)

open scoped Classical in
example [Fintype (SimpleClass C)] {n : ℕ}
    (rank : (Finset.univ.filter (· ∈ Tower.piece C n (fusionUnitClass ℂ))).card ≤ 3) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_stage_le_three rank)

example : GeneratorTest ↔ Palcoux.Theorem11 := generator_test_iff

example : CenterGeneratorTest ↔ Palcoux.Theorem11 := center_generator_test_iff

example : SelfDualSphericalTest ↔ Palcoux.Theorem11 := selfDual_spherical_test_iff

example : SelfDualGeneratorTest ↔ Palcoux.Theorem11 := selfDual_generator_test_iff

example [Fintype (SimpleClass C)] {n : ℕ}
    (bound : Fintype.card (SimpleClass C) ≤ Tower.orbitCount C n + 2) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_orbit_excess bound)

example [Fintype (SimpleClass C)]
    (bound : Fintype.card (SimpleClass C) ≤ Nat.card (fusionUniversalGradingGroup ℂ C) + 2) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_graded_rank bound)

example [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)
    (full : ∀ V l, Tower.PrimeOrbit.Test (C := C) V l → V = Set.univ) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_prime_support p hs full)

example [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)
    {a b : ℤ} (ha : Tower.PrimeOrbit.Minor x a) (hb : Tower.PrimeOrbit.Minor x b)
    (cop : IsCoprime a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_coprime_minors p hs s x ha hb cop

example [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)
    {a b : ℤ} (ha : Tower.PrimeOrbit.MatchingMinor x a) (hb : Tower.PrimeOrbit.Minor x b)
    (cop : IsCoprime a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_coprime_certificates p hs s x (.inr ha) (.inl hb) cop

section
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

example [Fintype (SimpleClass C)] (S : ClosedSimpleClasses ℂ C)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)
    (b : SimpleClass (Center S.Category))
    (only : ∀ i, Tower.localRow S b i ≠ 0 → i = x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_local_products S p hs s x b (m := 1) (.inl rfl) fun i ne nz => (ne (only i nz)).elim

end

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y a : SimpleClass C} (pair : Tower.piece C (n+1) x = {x,y})
    (ha : a ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1))
    (zero : fusionMultiplicity ℂ a.rep y.rep y.rep = 0)
    (actor : IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s a))) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_pair_zero_diagonal p hs s pair ha zero actor

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : SimpleClass C} (pair : Tower.piece C n x = {x,y})
    (S : ClosedSimpleClasses ℂ C)
    (proper : ¬ (fusionBasedRingData (C := C) ℂ).upperCentralSeries n ⊆ {i | S.mem i})
    (loops : ∀ a ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries n,
      (fusionBasedRingData (C := C) ℂ).Occurs a y y → S.mem a) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_pair_loop_gap s x pair S proper loops

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    {n : ℕ} {x y : SimpleClass C} (pair : Tower.piece C n x = {x,y})
    (no : ∀ a ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries n,
      (fusionBasedRingData (C := C) ℂ).Occurs a x y →
      (fusionBasedRingData (C := C) ℂ).Occurs a x x →
      ¬ (fusionBasedRingData (C := C) ℂ).Occurs a y y) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.SignedElimination.of_no_mixed_pair s pair no

example : MinimalTest ↔ Palcoux.Theorem11 := minimal_test_iff

example (test : MinimalTest) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_minimal_test test C)

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (p : PivotalStructure C) (hs : p.IsSpherical)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    {n t : ℕ} {x y a : SimpleClass C} (ne : x ≠ y) (pair : Tower.piece C (n+1) x = {x,y})
    (ha : a ∈ (fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1))
    (mix : (fusionBasedRingData (C := C) ℂ).Occurs a x y)
    (dim : fusionFPDim ℂ a.rep = t) (small : t < 9) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  have bound := Tower.actor_lower_bound p hs s ne pair ha mix (t := t) dim fail
  rw [ite_eq_left even] at bound
  exact small.not_ge bound

section
attribute [local instance] centerRigid
open scoped Classical MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)

include hs in
example (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (x : SimpleClass C) (sd : x.rep ≅ x.repᘁ) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (small : ¬ Tower.PairedGram x (Tower.bad C x) 6)
    (cubic : ¬ Tower.PowerGram x 3) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_power_gram p hs s x sd gen two small (by decide : Nat.Prime 3) (by decide) cubic

example {r u : SimpleClass C → ℤ} (hr : Tower.PowerRelation r 3) (hu : Tower.PowerRelation u 3)
    (miss : ¬ (9 : ℤ) ∣ Tower.inductionForm r u) :
    ∃ i, (r i ≠ 0 ∨ u i ≠ 0) ∧ ∃ z ∈ Tower.spectrum p hs i, 3 ∣ orderOf z :=
  hr.forces_order p hs hu (by decide) miss

end

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (even : Even (Nat.card (fusionUniversalGradingGroup ℂ C)))
    {n : ℕ} {x y : SimpleClass C} (ne : x ≠ y) (pair : Tower.piece C (n+1) x = {x,y})
    (small : Tower.mass Tower.Perron.f
      ((fusionBasedRingData (C := C) ℂ).upperCentralSeries (n+1)) < 156) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.Perron.of_small_pair_stage s weak even ne pair small

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {x y : SimpleClass C} (ne : x ≠ y) (pair : Tower.piece C 1 x = {x,y})
    (small : Tower.mass Tower.Perron.f
      ((fusionBasedRingData (C := C) ℂ).upperCentralSeries 1) < 650) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.Perron.of_first_pair_below_650 s two ne pair weak small

example : DegreeTwoGeneratorTest ↔ Palcoux.Theorem11 := degree_two_generator_test_iff

example : NonNaturalNormTest ↔ Palcoux.Theorem11 := nonNaturalNormTest_iff

example : MovingNormTest ↔ Palcoux.Theorem11 := movingNormTest_iff
example : CrossGeneratorTest ↔ Palcoux.Theorem11 := cross_generator_test_iff

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example [Fintype (SimpleClass C)] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (x : SimpleClass C) (n m : ℕ)
    (alone : ∀ j ∈ Tower.piece C n x, fusionDualClass ℂ j ∈ Tower.piece C m (fusionDualClass ℂ x) →
      j = x) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) :=
  Tower.of_isolated_overlap s x n m alone

example (test : DegreeTwoGeneratorTest) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_degree_two_generator_test test C)

example (test : SelfDualGeneratorTest) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_selfDual_generator_test test C)

example (test : CenterGeneratorTest) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_center_generator_test test C)

example [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C) ≤ 3) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_rank_le_three rank)

open scoped Classical in
example [Fintype (SimpleClass C)] (n : ℕ)
    (gen : (fusionBasedRingData (C := C) ℂ).upperCentralSeries n ⊆
      (fusionBasedRingData (C := C) ℂ).Generated {a | Tower.Quadratic C a})
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (X : C) [Simple X] (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ u) :=
  global_div_norm_of_quadratic_stage gen s X u

example (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (same : ∀ x a : SimpleClass C, ¬ IsTensorInvertible x.rep → ¬ IsTensorInvertible a.rep →
      squaredNormOfIso ℂ (s a) = squaredNormOfIso ℂ (s x)) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_common_noninvertible_norm s same)

example [Fintype (SimpleClass C)] (n : ℕ)
    (test : ∀ (x : SimpleClass C) (V : Set (SimpleClass C)), ¬ Tower.ObstructionSet C n x V) :
    Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_no_obstruction test)

example (nil : IsNilpotentFusion C) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_nilpotent nil)

example (nil : ∀ (X : C) [Simple X], LocalChain.NilpotentSide X) : Palcoux.Intrinsic C :=
  Palcoux.intrinsic_iff.mpr (divisibility_of_nilpotent_sides nil)

example (X : C) [Simple X] (nil : LocalChain.NilpotentSide X)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (u : X ≅ (doubleDual C).obj X) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ u) :=
  LocalChain.global_div_norm_of_nilpotent_side X nil s u

example [Fintype (SimpleClass C)] (nil : IsNilpotentFusion C)
    (p : PivotalStructure C) (hs : p.IsSpherical) (V : C) :
    BoundedDiagonal p V (sumSquares p) :=
  boundedDiagonal_of_nilpotent nil p hs V

open Tower.Obstruction in
example : table.Laws 0 id ∧
    ¬ IsIntegral ℤ ((table.globalFPDim : ℂ) ^ 2 / (table.fpDim 1 : ℂ) ^ 2) :=
  ⟨laws, failure_complex⟩

end

section
open MonoidalCategory BlockMorita
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion Local.diagonalPreadditive ClosedSimpleClasses.fusionCategory

-- The ordinary-to-strong implication is a theorem about all fusion categories.
-- No geometric reference or choice of graded extension occurs in its type.
example :
    (∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], FPDivisibility C) ↔
    (∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C], StrongFrobenius C) :=
  Palcoux.corollary92

section
open External
variable (eg : EsnaultGroechenig) (pure : PureBraids) (sec : OrderedForms) (inj : OrderedBoundary)
include eg pure sec inj

example {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
    (pu : IsPseudoUnitary C) : StrongFrobenius C :=
  Palcoux.strong_of_pseudoUnitary_of_references eg pure sec inj pu

-- Both module quotients start from the action, with no linking data or FP vector.
example {C M : Type 1} [Category.{0} C] [Category.{0} M] [FusionCategory ℂ C]
    [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M] [FiniteAbelianCategory ℂ M]
    [LinearModuleCategory C M ℂ] [Nonempty (SimpleClass M)] [Fintype (SimpleClass C)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (J : M) [Simple J]
    {H : C} (a : ModuleInternalHom C J J H) :
    let L := (Linking.canonical irr ss).link
    IsIntegral ℤ (TensorCategory.globalDim ℂ C ^ 2 / L.squaredNorm J) ∧
    IsIntegral ℤ ((Local.generated H).categoricalDim ^ 2 / L.squaredNorm J) := by
  let := SimpleClass.fintype ℂ M
  constructor
  · rw [FusionCategory.intrinsicDim_eq ℂ C (simpleDoubleDualIso ℂ)]
    exact (Palcoux.theorem12_of_references eg pure sec inj irr ss).1 _ J
  · exact Palcoux.local_module_of_references eg pure sec inj irr ss (Local.generated H)
      a (Local.mem_generated H)

-- The positive root in (1.2) works without a braiding or a choice of pivotal structure.
example {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (X : C) [Simple X] :
    IsIntegral ℤ ((Local.generated (X ⊗ (Xᘁ : C))).categoricalDim /
      (Palcoux.positiveNorm X : ℂ)) := by
  let s := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X).some
  rw [Palcoux.positiveNorm, squaredNorm_eq_of_scalar ℂ s]
  exact (Local.equation1_2_of_references eg pure sec inj X s).1

-- Theorem 1.4, including coincident endpoints.
example {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    {J : A} [Simple J] (hj : block u v J) (h : Local.generated (LocalTrace.blockEnd hj) ≤ E)
    (s : J ≅ (doubleDual A).obj J) :
    IsIntegral ℤ (E.categoricalDim ^ 2 / blockNormOfIso ℂ u v s) :=
  (Local.theorem1_4_of_references eg pure sec inj E hj h s).1

example {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    (V : FiniteModuleRep ℂ H) [Simple V] : Module.finrank ℂ V.V ∣ Module.finrank ℂ H :=
  Palcoux.kaplanskySixth_of_references eg pure sec inj V

end

-- Theorem 1.4, with only the strong Frobenius hypothesis on the smaller diagonal.
-- In particular there is no distinctness, global divisibility or odd-product input.
example {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    (J : Block u v) [Simple J] (h : Local.generated (LocalBlock.homObj J J) ≤ E)
    (strong : StrongFrobenius E.Category) :
    IsIntegral ℤ (E.fpDim / Real.sqrt (fusionFPDim ℂ (LocalBlock.homObj J J))) :=
  Local.theorem1_4_fp u v E J ((Local.generated_le_iff E _).mp h) strong

-- The adjoint criterion in (11.1) requires no commutativity or braiding.
example {C : Type*} [Category* C] [FusionCategory ℂ C] (X : C) [Simple X] :
    LocalChain.localSubcategory X = adjointSubcategory (LocalChain.generated X) ↔
      LocalChain.localSubcategory X = LocalChain.localSubcategory (Xᘁ : C) :=
  (LocalChain.proposition111 X).2.1.trans (LocalChain.proposition111 X).2.2

-- Unconditional positive-root version of (1.2) for braided C.
example {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (X : C) [Simple X] :
    IsIntegral ℤ ((Local.generated (X ⊗ (Xᘁ : C))).categoricalDim /
      (Palcoux.positiveNorm X : ℂ)) :=
  (LocalChain.local_divisibility_braided X).1

end

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (p : PivotalStructure C)
    (X V : C) [Simple X] (D : ℂ)

-- Any pair of dual bases gives the manuscript's formula on the full block.
example {ι : Type*} [Fintype ι] (f g : ι → (V ⟶ V)) (h : TraceDual ℂ p f g) :
    blockAction ℂ X X V (End.of (D • ∑ i, f i ⊗ₜ[ℂ] g i)) =
      (D / pivotalDimension ℂ p X) • (TensorProduct.comm ℂ (X ⟶ V) (X ⟶ V)).toLinearMap := by
  rw [← traceTensor_eq_sum ℂ p D h]
  exact diagonal_action ℂ p X V D

example : blockAction ℂ X X V (diagonal ℂ p V D ^ 2) =
    (D / pivotalDimension ℂ p X) ^ 2 • 1 :=
  diagonal_sq ℂ p X V D

-- The estimate concerns all powers of the whole endomorphism.
example (i : X ⟶ V) (q : V ⟶ X) (hi : i ≫ q = 𝟙 X)
    (h : BoundedDiagonal p V D) : IsIntegral ℤ (D / pivotalDimension ℂ p X) :=
  isIntegral_of_bounded_diagonal p i q hi D h

variable (s : ∀ j : SimpleClass C, j.rep ≅ (doubleDual C).obj j.rep)
    (u : X ≅ (doubleDual C).obj X)

example (h : AllCentralBounds) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_central_bounds s X u h

example (h : LocalConstructions) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_local_constructions s X u h

example (h : RecoupledCenter.AllInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_target_presentations s X u h

example (h : RecoupledCenter.AllStructuralInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_structural_inputs s X u h

example (h : RecoupledCenter.AllBraidInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_braid_inputs s X u h

example (h : RecoupledCenter.AllDirectedInputs) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_directed_inputs s X u h

example (h : RecoupledCenter.CenterCharacters) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_center_characters s X u h

example (h : RecoupledCenter.ModularSpectrum) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_modular_spectrum s X u h

example (h : Palcoux.Proposition41) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_proposition41 s X u h

example (h : Palcoux.HighPure) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_highPure s X u h

example (h : Palcoux.DiagonalCharacters) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_diagonal_characters s X u h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.OrderedGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_geometry s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.PeriodMatching) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_matching s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.FiniteDiskGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_finite_disks s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.AttachmentGeometry) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_attachments s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.DiskPaths) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_paths s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.DiskRigidity) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_disks s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (h : Palcoux.CutRigidity) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_cuts s X u eg h

example (eg : Sphere.ConfigurationIntegrality) (ss : Palcoux.PureSemisimplicity)
    (det : Palcoux.BoundaryDetection) (per : Palcoux.CoherentPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_pure_geometry s X u eg ss det per

example (eg : Sphere.ConfigurationIntegrality) (ss : Palcoux.BraidSemisimplicity)
    (det : Palcoux.BoundaryDetection) (per : Palcoux.CoherentPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_braid_geometry s X u eg ss det per

example (eg : Sphere.ConfigurationIntegrality) (ss : Palcoux.BraidSemisimplicity)
    (det : Palcoux.BoundaryDetection) (per : Palcoux.FiveCutPeriods) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_five_cuts s X u eg ss det per

section
variable (eg : External.EsnaultGroechenig) (pure : External.PureBraids)
    (sec : External.OrderedForms) (inj : External.OrderedBoundary)
include eg pure sec inj

example : Palcoux.Theorem11 := Palcoux.theorem11_standard_of_references eg pure sec inj

example : AllCentralBounds := Palcoux.central_bounds_of_references eg pure sec inj

-- No double-dual comparisons, pivot or braiding on C as input.
example :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C ^ 2 / squaredNorm ℂ X) ∧
    IsIntegral ℤ (TensorCategory.globalDim ℂ C / (Palcoux.positiveNorm X : ℂ)) ∧
    ∀ q : PivotalStructure C, IsIntegral ℤ (TensorCategory.globalDim ℂ C / pivotalDimension ℂ q X) :=
  Palcoux.theorem11_intrinsic X eg pure sec inj

omit eg in
example (cover : External.OnConfigurationCovers) : Palcoux.Intrinsic C :=
  Palcoux.theorem11_of_configuration_covers cover pure sec inj C

example : IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_of_references s X u eg pure sec inj

example : IsIntegral ℤ (categoricalDimOfIso ℂ s / (Real.sqrt (squaredNormOfIso ℂ u).re : ℂ)) :=
  (Palcoux.theorem11_full_of_references s X u eg pure sec inj).2.1

include u in
example : IsIntegral ℤ (categoricalDimOfIso ℂ s / pivotalDimension ℂ p X) :=
  (Palcoux.theorem11_full_of_references s X u eg pure sec inj).2.2 p
end

example [BraidedCategory C] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u) :=
  Palcoux.theorem11_braided s X u

example [BraidedCategory C] [Fintype (SimpleClass C)] :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / pivotalDimension ℂ p X) :=
  (divisibility_of_braided C).pivotal p s X

example [BraidedCategory C] (pu : IsPseudoUnitary C) :
    IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / fusionFPDim ℂ X) :=
  (divisibility_of_braided C).fpDim pu X
end

section
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C)

example : (exceptionalPlaces p).Finite := exceptionalPlaces_finite p

example (h : ExceptionalTraceEstimates p) : CentralBounds p :=
  centralBounds_of_exceptional_traces p h
end

#print axioms Palcoux.theorem11_iff_central_bounds
#print axioms Palcoux.theorem11_of_exceptional_traces
#print axioms Palcoux.theorem11_of_local_constructions
#print axioms Palcoux.theorem11_of_center_inputs
#print axioms Palcoux.theorem11_of_target_presentations
#print axioms Palcoux.theorem11_of_marked_lifts
#print axioms Palcoux.theorem11_of_structural_inputs
#print axioms Palcoux.theorem11_of_braid_inputs
#print axioms Palcoux.theorem11_of_directed_inputs
#print axioms Palcoux.theorem11_of_center_characters
#print axioms Palcoux.theorem11_of_modular_spectrum
#print axioms Palcoux.theorem11_of_proposition41
#print axioms Palcoux.theorem11_of_highPure
#print axioms Palcoux.theorem11_of_adjoint
#print axioms Palcoux.theorem11_of_diagonal_characters
#print axioms Palcoux.theorem11_of_geometry
#print axioms Palcoux.theorem11_of_matching
#print axioms Palcoux.theorem11_of_finite_disks
#print axioms Palcoux.theorem11_of_attachments
#print axioms Palcoux.theorem11_of_paths
#print axioms Palcoux.theorem11_of_disks
#print axioms Palcoux.theorem11_of_cuts
#print axioms Palcoux.theorem11_of_pure_geometry
#print axioms Palcoux.theorem11_of_braid_geometry
#print axioms Palcoux.theorem11_of_five_cuts
section
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C] (X U : C)
open BraidCoinvariants CategoryTheory.MonoidalCategory

example : Algebra.FiniteType ℂ (InvariantAlgebra X) :=
  finiteType_invariants_complex X

example : Module.Finite (InvariantAlgebra X) (ColumnModule X U) :=
  finite_columns_complex X U

example (m : Ideal (InvariantAlgebra X)) [m.IsMaximal] :
    Module.finrank ℂ (𝟙_ C ⟶ (fiberModel X m).A) = 1 :=
  (fiberModel X m).connected
end
#print axioms FullFiber.lagrangian
#print axioms FullFiber.modular_lagrangian
#print axioms FullFiber.modular_localized_simple
#print axioms FullFiber.modular_localized
#print axioms FullFiber.lemma24
#print axioms FullFiber.relativeBar
#print axioms Hochschild.homology_lift_split
#print axioms Hochschild.homology_lift_iso
#print axioms FullFiber.modular_high_degree
#print axioms FiberPairing.cup_mul

section
open scoped CatLib.IndTensor
open BraidCoinvariants.IndAlgebra CategoryTheory.MonoidalCategory
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C] (X : C)

example : IsCommMonObj (total X) := inferInstance

example (V : Ind C) : Projective (Hochschild.freeBimod (total X) V) :=
  Hochschild.coinvariant_free_projective X V

example (p : PivotalStructure C) :
    Limits.PreservesFiniteColimits (Hochschild.indTrace p (total X)) :=
  Hochschild.indTrace_rightExact p _

noncomputable example (p : PivotalStructure C) (V : Ind C) :
    (Hochschild.indTrace p (total X)).obj (Hochschild.freeBimod (total X) V) ≃ₗ[ℂ]
      (𝟙_ (Ind C) ⟶ total X ⊗ V) :=
  Hochschild.coinvariant_trace_free p X V

noncomputable example (p : PivotalStructure C) (n : ℕ) :
    (Hochschild.indComplex p (total X)).homology n ≅ Hochschild.derivedTrace p (total X) n :=
  Hochschild.coinvariant_homology p X n

example (p : PivotalStructure C) (n : ℕ) :
    letI := homologyModule X p n
    Module.Finite (BraidCoinvariants.InvariantAlgebra X)
      ((Hochschild.indComplex p (total X)).homology n) :=
  homology_finite X p n

noncomputable example (p : PivotalStructure C) :
    (Hochschild.Bar.ordinaryWindow (total X) ℂ).homology ⟶
      (Hochschild.indComplex p (total X)).homology 3 :=
  Hochschild.Bar.mapThree _ (Hochschild.indRotation p)
end

#print axioms BraidCoinvariants.IndAlgebra.columnsEquiv_product
#print axioms Hochschild.coinvariant_resolutions
#print axioms Hochschild.traceFunctor_free
#print axioms Hochschild.coinvariant_trace_free
#print axioms Hochschild.indTrace_rightExact
#print axioms Hochschild.Invariant.trace_eq
#print axioms BraidCoinvariants.IndAlgebra.regular_finiteBimod
#print axioms BraidCoinvariants.IndAlgebra.finite_kernel
#print axioms BraidCoinvariants.IndAlgebra.finite_presentation
#print axioms BraidCoinvariants.IndAlgebra.free_finite
#print axioms BraidCoinvariants.IndAlgebra.regular_resolution
#print axioms Hochschild.derivedTraceZero
#print axioms Hochschild.Bar.resolution
#print axioms Hochschild.Bar.comparison
#print axioms Hochschild.coinvariant_homology
#print axioms BraidCoinvariants.IndAlgebra.trace_free_finite
#print axioms Hochschild.finite_derived
#print axioms BraidCoinvariants.IndAlgebra.derivedTrace_finite
#print axioms Hochschild.Bar.coefficient_apply
#print axioms Hochschild.Bar.mapThree_scalar
#print axioms Hochschild.Bar.mapChains_scalar
#print axioms ColoredBraid.Dilation.scale_mul
#print axioms ColoredBraid.Dilation.spans_homology_all
#print axioms BraidCoinvariants.IndAlgebra.homology_smul
#print axioms BraidCoinvariants.IndAlgebra.homology_finite
#print axioms BraidCoinvariants.IndAlgebra.comparison_cokernel_finite
#print axioms BraidCoinvariants.IndAlgebra.comparison_power_of_fiber
#print axioms ColoredBraid.Dilation.homologyGrading
#print axioms ColoredBraid.Dilation.high_degree_image
#print axioms Hochschild.Bar.lifts_iff
#print axioms ColoredBraid.Dilation.localLifting_iff
#print axioms ColoredBraid.Dilation.high_comparison
#print axioms ColoredBraid.Dilation.high_period_endpoints
#print axioms Hochschild.extend_comparison
#print axioms Hochschild.clear_segment
#print axioms Hochschild.clear_derived
#print axioms BraidCoinvariants.IndAlgebra.localExactFor_of_points
#print axioms Hochschild.Bar.local_factor
#print axioms Hochschild.Bar.local_factor_image
#print axioms BraidCoinvariants.IndAlgebra.local_insertion_image
#print axioms BraidCoinvariants.IndAlgebra.localLifting_of_insertion
#print axioms Hochschild.compareTwo_injective
#print axioms Hochschild.selected_induction
#print axioms Hochschild.Bar.inserts_ordinary
#print axioms BraidCoinvariants.IndAlgebra.exactAtPoints_cokernel
#print axioms BraidCoinvariants.IndAlgebra.localLifting_of_middle
#print axioms Hochschild.Bar.front_contraction
#print axioms Hochschild.Bar.lift_middle_cycle
#print axioms BraidCoinvariants.BaseColumns.simple_sections
#print axioms BraidCoinvariants.IndAlgebra.middleExact_of_free
#print axioms BraidCoinvariants.IndAlgebra.localLifting_of_free_split
#print axioms Hochschild.Bar.project_balance
#print axioms BraidCoinvariants.IndAlgebra.splitAt_of_separable
#print axioms BraidCoinvariants.IndAlgebra.localLifting_of_lemma24
#print axioms FullFiber.simple_lemma24
#print axioms ColoredBraid.Dilation.localLifting_of_colors
#print axioms ColoredBraid.Dilation.high_comparison_of_colors
#print axioms ColoredBraid.Dilation.period_endpoints_of_colors
#print axioms exists_small_braided
#print axioms FullFiber.diagonal_localLifting
#print axioms FullFiber.diagonal_comparison
#print axioms FullFiber.exists_diagonal_comparison
#print axioms TwistQuotient.interval_class_zero
#print axioms Hochschild.atZero_fixed
#print axioms Hochschild.atOne_fixed
#print axioms FullFiber.product_slides
#print axioms indTwist_slide
#print axioms ColoredBraid.Dilation.high_intervals
#print axioms FullFiber.diagonal_intervals
#print axioms Hochschild.Bar.classThree_in_range_iff
#print axioms Hochschild.Bar.period_endpoints
#print axioms FullFiber.localChainsThree
#print axioms ColoredBraid.ContentGrading.high_degree_zero
#print axioms invariant_of_epic_mul
#print axioms BraidCoinvariants.finiteType_invariants_complex
#print axioms BraidCoinvariants.finite_columns_complex
#print axioms BraidCoinvariants.finiteType_invariants
#print axioms ColumnStages.card_le
#print axioms GradedColumn.exists_periodic_algebra
#print axioms Hochschild.period_factors_of_localization
#print axioms TwistQuotient.vanishing
#print axioms highUnitBraidCharacters_iff
#print axioms FiltrationSquare.ofSubmodules
#print axioms detValue_subquotient_le
#print axioms contraction_defect
#print axioms ScalarLift.decompose_outer
#print axioms ScalarLift.cup_parts
#print axioms ScalarLift.aroundAdj
#print axioms ScalarLift.middle_loss
#print axioms WordCoordinates.column_bound
#print axioms WordCoordinates.realize_columns
#print axioms WordCoordinates.left_projection
#print axioms WordCoordinates.cut_compare
#print axioms WordCoordinates.cut_laws
#print axioms WordCoordinates.cut_projection
#print axioms LeftSplit.induced
#print axioms LeftSplit.splitsSum
#print axioms ScalarLift.middle_splits
#print axioms CutInduced.basis
#print axioms CutInduced.width
#print axioms WordCoordinates.cut_pair_of_frame
#print axioms WordCoordinates.CutPair.variation_bound
#print axioms WordCoordinates.CutPair.weighted_loss
#print axioms WordCoordinates.Context.quotient
#print axioms WordCoordinates.Context.collapse_bound
#print axioms WordCoordinates.Context.stages
#print axioms WordCoordinates.Context.Stages.insert
#print axioms WordCoordinates.Context.Stages.contract
#print axioms WordCoordinates.Context.Stages.loss
#print axioms WordCoordinates.Context.Stages.change_lower
#print axioms BasisPair.Projects.part_eq
#print axioms BasisPair.two
#print axioms BasisPair.three
#print axioms BasisPair.Projects.width
#print axioms TensorCut.sides_nat
#print axioms TensorCut.Split.restrict
#print axioms TensorCut.Split.project
#print axioms TensorCut.Fits.restrict
#print axioms TensorCut.quotient
#print axioms TensorCut.Fits.regroup
#print axioms BasisPair.Restricts.defect
#print axioms TensorCut.meet
#print axioms TensorCut.image_quotient
#print axioms TensorCut.splits
#print axioms TensorCut.Family.Upper.three
#print axioms TensorCut.Family.Upper.refine
#print axioms TensorCut.slide_isometry
#print axioms TensorCut.restore_killed
#print axioms TensorCut.restore_image
#print axioms TensorCut.restore_norm
#print axioms TensorCut.step_loss
#print axioms TensorCut.Family.Upper.all_middle
#print axioms TensorCut.Family.upper_iterate
#print axioms TensorCut.Family.Upper.nonneg
#print axioms WordCoordinates.scalarLifts_of_frame
#print axioms StructuralMoves.coordinates_of_presentation
#print axioms DiagonalObject.contractive_of_presentation
#print axioms LocalConstructions.of_presentations
#print axioms CyclicContraction.product_isIntegral
#print axioms Polarization.multinomial_bound
#print axioms Polarization.of_log_loss
#print axioms Polarization.polar_diagonal
#print axioms Polarization.invariant
#print axioms Polarization.integral_invariant
#print axioms PlacePermutation.pivot
#print axioms PlacePermutation.alternating_zero
#print axioms PlacePermutation.span_good
#print axioms PlacePermutation.integral_span
#print axioms PlacePermutation.integral_evaluation
#print axioms FiniteBicommutant.mem_span
#print axioms PlacePermutation.orbit_functional
#print axioms PlacePermutation.gl_dense
#print axioms PlacePermutation.schur_weyl
#print axioms PlacePermutation.integral_commutant
#print axioms PlacePermutation.unbalanced_zero
#print axioms PlacePermutation.coefficients_intertwine
#print axioms PlacePermutation.integral_mixed
#print axioms PlacePermutation.multilinear_test
#print axioms PlacePermutation.of_contractions
#print axioms Fischer.adjoint
#print axioms Cayley.inner_omega
#print axioms Cayley.row_power
#print axioms Cayley.term_insert
#print axioms Cayley.cayley
#print axioms Cayley.inner_D_pow
#print axioms Cayley.average_D
#print axioms Cayley.average_right
#print axioms Cayley.average_bound
#print axioms Reynolds.avg_translate
#print axioms Reynolds.integrate_bound
#print axioms Reynolds.orbit_constant
#print axioms Reynolds.act_lifts
#print axioms Reynolds.mixed_orbit_constant
#print axioms Reynolds.orbit_constants
#print axioms Reynolds.valued_specialization
#print axioms Reynolds.specialize_act
#print axioms Reynolds.unit_ball
#print axioms Reynolds.integral_basis_extension
#print axioms ValuedDescent.closed
#print axioms ValuedDescent.Realizable.embed
#print axioms ValuedDescent.of_embed
#print axioms ValuedDescent.incomparable
#print axioms ValuedDescent.simultaneous
#print axioms ValuedDescent.valued_conjugate
#print axioms ValuedDescent.Realizable.algebraic
#print axioms ValuedDescent.threshold
#print axioms ValuedDescent.realize_cut
#print axioms ValuedDescent.sphere
#print axioms ValuedDescent.polynomial_comparisons
#print axioms ValuedDescent.rational
#print axioms ValuedDescent.realize_closed
#print axioms ValuedDescent.extend_valuation
#print axioms ValuedDescent.realize
#print axioms Reynolds.map_act
#print axioms Reynolds.lift_group
#print axioms Reynolds.descend_basis
#print axioms Reynolds.finite_group_field
#print axioms Reynolds.integral_basis_finite
#print axioms Reynolds.integral_basis_in
#print axioms ValuedDescent.closed_residue
#print axioms UltraLimit.closed
#print axioms UltraLimit.size_eq_zero
#print axioms UltraLimit.nonarchimedean
#print axioms UltraLimit.abs_incl
#print axioms UltraLimit.tendsto_residue
#print axioms UltraLimit.spherical
#print axioms UltraLimit.surjective
#print axioms UltraLimit.limit_cardinal
#print axioms UltraLimit.complex_equiv
#print axioms UltraLimit.complex_spherical
#print axioms residue_prime_of_finitePlace
#print axioms exists_spherical_of_finitePlace
#print axioms ValuedDescent.coefficient_section
#print axioms inverseNorm_gauge
#print axioms bounded_rigidForm
#print axioms fusion_specialization
#print axioms valuation_specialization
#print axioms UltraLimit.limit_gauge
#print axioms algebraic_of_finite_fibers
#print axioms common_point_of_finite_fibers
#print axioms GaugeData.joint_eval
#print axioms GaugeData.same_orbit
#print axioms GaugeData.finiteChoices_map
#print axioms GaugeData.valuation_reduction
#print axioms UltraLimit.limit_joint
#print axioms BraidCoordinates.coord_tensorator
#print axioms BraidCoordinates.entries_change
#print axioms BraidCoordinates.pull
#print axioms BraidCoordinates.finite
#print axioms UltraLimit.limit_braid
#print axioms LineScales.recoupling
#print axioms LineScales.braid_map
#print axioms Vacuum.transform
#print axioms Vacuum.correction
#print axioms UltraLimit.Specializes.unit_limit
#print axioms UltraLimit.limit_vacuum
#print axioms UltraLimit.limit_structural
#print axioms UltraLimit.MatrixLimit.invertible
#print axioms UltraLimit.BasisLimit.integral
#print axioms LocalTensor.transfer
#print axioms LocalTensor.complex_return
#print axioms LocalTensor.pad_block
#print axioms LocalTensor.integral_of_packed
#print axioms LocalTensor.stages
#print axioms LocalTensor.simultaneous
#print axioms TreeFrame.reconstruct
#print axioms TreeFrame.trace_dual
#print axioms TreeFrame.bounded_comparison
#print axioms TreeFrame.join
#print axioms FusionTree.frame
#print axioms FusionTree.bounded_units
#print axioms TreeFrame.projection_le
#print axioms FusionTree.vertex_row
#print axioms FusionTree.compare
#print axioms FusionTree.compare_lattices
#print axioms FusionTree.compare_normalized
#print axioms FusionTree.coord_bound
#print axioms TreeFrame.row_transport
#print axioms BraidCoordinates.slot_repr
#print axioms BraidCoordinates.gauge_slot
#print axioms BraidCoordinates.moving_frame
#print axioms BraidCoordinates.braid_coeff
#print axioms BraidCoordinates.braid_bound
#print axioms BraidCoordinates.vacuum_bound
#print axioms BraidCoordinates.left_orthogonal
#print axioms BraidCoordinates.right_orthogonal
#print axioms BraidCoordinates.left_forward
#print axioms BraidCoordinates.right_backward
#print axioms BraidCoordinates.forward_coeff
#print axioms BraidCoordinates.backward_coeff
#print axioms BraidCoordinates.forward_bound
#print axioms BraidCoordinates.backward_bound
#print axioms BraidCoordinates.limit_frames
#print axioms BraidCoordinates.gauge_realize
#print axioms BraidCoordinates.realize_limit
#print axioms BraidCoordinates.Structural.specialize
#print axioms BraidCoordinates.specialize_family
#print axioms BraidCoordinates.simultaneous_frames
#print axioms inversePairing_independent
#print axioms TreeFrame.inverse_entry
#print axioms BraidCoordinates.unit_tree
#print axioms BraidCoordinates.coord_tree
#print axioms BraidCoordinates.carry_tensor
#print axioms BraidCoordinates.WordExpression.of_coordinates
#print axioms BraidCoordinates.WordExpression.vacuum_col
#print axioms BraidCoordinates.WordExpression.vacuum_row
#print axioms BraidCoordinates.WordExpression.braid_words
#print axioms BraidCoordinates.WordExpression.assoc_words
#print axioms BraidCoordinates.WordExpression.assoc_inv_words
#print axioms BraidCoordinates.WordExpression.left_unit
#print axioms BraidCoordinates.WordExpression.right_unit
#print axioms BraidCoordinates.comp_entry
#print axioms BraidCoordinates.tensor_entry
#print axioms BraidCoordinates.trace_entry
#print axioms BraidCoordinates.inverse_expression
#print axioms TensorAxes.block
#print axioms FusionTree.change_tensor_repr
#print axioms FusionTree.change_bilinear
#print axioms PackedBlock.integral
#print axioms FusionTree.stage_ops
#print axioms FusionTree.stage_trace
#print axioms FusionTree.word_lattice
#print axioms FusionTree.WordLattice.iso_isometry
#print axioms BraidCoordinates.operation_entries
#print axioms BraidCoordinates.structural_arrows
#print axioms BraidCoordinates.word_frame_bounds
#print axioms BraidCoordinates.simultaneous_words
#print axioms BraidCoordinates.word_lattice_at_place
#print axioms BraidCoordinates.exists_word_lattice
#print axioms Contraction.sum_edge
#print axioms Contraction.corner_join
#print axioms Contraction.Diagram.chain
#print axioms Contraction.last_loop
#print axioms Contraction.Scaled.join
#print axioms Contraction.Scaled.internal
#print axioms Contraction.Scaled.final
#print axioms Contraction.Own.merge
#print axioms Contraction.eliminate_sum
#print axioms Contraction.eliminate_scaled
#print axioms Contraction.graph_le
#print axioms Contraction.incident_card
#print axioms Contraction.pair_wire
#print axioms Contraction.pair_le
#print axioms Contraction.contractions_of_closed
#print axioms LocalTensor.contraction_bounds
#print axioms BraidCoordinates.word_lattice_of_diagrams
#print axioms Contraction.Bundle.Same.tensor
#print axioms Contraction.Bundle.Built.split
#print axioms Contraction.Bundle.Built.split_left
#print axioms Contraction.glue_sum
#print axioms Contraction.closeRight_test
#print axioms Contraction.loop_sum
#print axioms Contraction.Expansion.bound
#print axioms Contraction.Expansion.trace
#print axioms Contraction.Expansion.meridian
#print axioms Contraction.Bundle.resolved_rect
#print axioms Contraction.Realizes.join
#print axioms Contraction.Realizes.loop
#print axioms Contraction.Diagram.realizes
#print axioms Contraction.closed_of_links
#print axioms Contraction.Ports.atVertex
#print axioms Contraction.Ports.two
#print axioms Contraction.diagram_bounds
#print axioms Contraction.OnPorts.constant
#print axioms Contraction.OnPorts.bilinear
#print axioms Contraction.OnPorts.pairing
#print axioms Contraction.OnPorts.twoOutput
#print axioms Contraction.composeHom_bent
#print axioms Contraction.traceHom_bent
#print axioms Contraction.Expansion.dualTensor
#print axioms Contraction.tensorHom_model
#print axioms Contraction.inverseCup_test
#print axioms Contraction.Expansion.inverseCup
#print axioms Contraction.Mark.resolved
#print axioms Contraction.Mark.composition
#print axioms Contraction.Mark.parallel
#print axioms Contraction.Mark.trace
#print axioms Contraction.Mark.inverse
#print axioms Contraction.operations_on_ports
#print axioms Contraction.word_diagrams
#print axioms Contraction.Mark.crossing
#print axioms BraidCoordinates.fixed_moves
#print axioms BraidCoordinates.word_lattice_of_links
#print axioms Contraction.colored_closure_isIntegral
#print axioms Contraction.framing_mem
#print axioms Contraction.braidValues_integral
#print axioms Contraction.integral_links_of_characters
#print axioms BraidCoordinates.word_lattice_of_characters
#print axioms FusionTree.SumFrame.entry_assemble
#print axioms FusionTree.SumFrame.norm_le_iff
#print axioms FusionTree.SumFrame.comp
#print axioms FusionTree.SumFrame.trace
#print axioms FusionTree.SumFrame.tensor_le
#print axioms FusionTree.SumFrame.single
#print axioms FusionTree.SumFrame.test
#print axioms FusionTree.SumFrame.orth
#print axioms FusionTree.Presentations.eval_tensor
#print axioms FusionTree.Presentations.hasFrame
#print axioms FusionTree.Presentations.trace
#print axioms FusionTree.Presentations.orth
#print axioms FusionTree.Presentations.sourceNorm
#print axioms FusionTree.Presentations.size_lift
#print axioms FusionTree.Presentations.size_join
#print axioms FusionTree.Presentations.supports
#print axioms BraidCoordinates.source_norm_of_characters
#print axioms FusionTree.SumFrame.pull_frames
#print axioms FusionTree.SumFrame.frames_of_dimensions
#print axioms DiagonalObject.cleared_of_word_lattice
#print axioms DiagonalObject.DiagonalWords.trace
#print axioms DiagonalObject.DiagonalWords.contractive
#print axioms DiagonalObject.HasTransfer.contractive
#print axioms DiagonalObject.exceptional_of_lattices
#print axioms BraidCoordinates.exceptional_of_characters
#print axioms trace_pullback
#print axioms dimension_pullback
#print axioms nondegenerate_pullback
#print axioms modular_pullback
#print axioms RecoupledCenter.modular
#print axioms RecoupledCenter.dimension
#print axioms exceptional_of_center_inputs
#print axioms divisibility_of_center_inputs
#print axioms FusionTree.WordLattice.dual_coordinate
#print axioms FusionTree.Box.comp_le
#print axioms FusionTree.Box.tensor_le
#print axioms FusionTree.Box.trace_le
#print axioms FusionTree.Box.test
#print axioms FusionTree.Exterior.word_lattice
#print axioms FusionTree.Exterior.covers
#print axioms FusionTree.Exterior.supports
#print axioms FusionTree.Exterior.sums_le
#print axioms ExteriorFunctor.compare_monoidal
#print axioms ExteriorFunctor.lift_le
#print axioms CentralLift.natural
#print axioms CentralLift.pair_lift
#print axioms FusionTree.Paired.map
#print axioms FusionTree.SumFrame.dualImage_le
#print axioms FusionTree.Partner.tensor_cup
#print axioms FusionTree.Partner.tensor_eval
#print axioms BraidCoordinates.SmallPartner.mates
#print axioms BraidCoordinates.Pairings.scalars
#print axioms BraidCoordinates.Pairings.mates
#print axioms CentralLift.lift_unit_pair
#print axioms CentralLift.rows
#print axioms CentralLift.source
#print axioms CentralLift.matrixSource
#print axioms RecoupledCenter.factor_ne
#print axioms RecoupledCenter.factor_le
#print axioms RecoupledCenter.source
#print axioms IntegralPresentation.prod
#print axioms IntegralPresentation.close
#print axioms PairSource.accepts
#print axioms PairSource.cleared
#print axioms PairSource.contractive
#print axioms RecoupledCenter.exceptional
#print axioms RecoupledCenter.divisibility
#print axioms WordNormBounds.shifts_of_word_sums
#print axioms WordNormBounds.DirectSumBounds.hasWordSums
#print axioms IntegralPresentation.wordSums
#print axioms FusionTree.SumFrame.flatten
#print axioms FusionTree.Presentations.hasSums
#print axioms TargetTags.recover
#print axioms TargetTags.tensor_mem
#print axioms TargetTags.dual_mem
#print axioms TargetTags.eval_tensor
#print axioms TargetTags.trace
#print axioms TargetTags.covers
#print axioms TargetTags.retract
#print axioms TargetTags.crossing
#print axioms TargetTags.eval_μ
#print axioms DiagonalObject.MarkedPowers.iterate
#print axioms DiagonalObject.MarkedPowers.expansion
#print axioms DiagonalObject.MarkedPowers.trace
#print axioms DiagonalObject.MarkedWires.close
#print axioms DiagonalObject.MarkedWires.ratio
#print axioms DiagonalObject.MarkedWires.contractive
#print axioms DiagonalObject.MarkedWires.powers_le
#print axioms IntegralPresentation.coordinates
#print axioms DiagonalObject.MarkedWires.local_bound
#print axioms SourceMark.source_tensor
#print axioms SourceMark.prod_lifts
#print axioms SourceMark.Coherent.assoc_hom
#print axioms SourceMark.Coherent.right_inv
#print axioms SourceMark.Cups.pair
#print axioms SourceMark.presentation
#print axioms SourceMark.covers
#print axioms SourceMark.liftable
#print axioms SourceMark.caps
#print axioms FusionTree.SumFrame.projection_le
#print axioms FusionTree.SumFrame.frame_at
#print axioms CentralLift.hasSums
#print axioms CentralLift.mate_pair
#print axioms CentralLift.marked_rows
#print axioms SourceMark.Wiring.local_bound
#print axioms CentralLift.rows_wiring
#print axioms CentralLift.local_bound
#print axioms CentralLift.fitted_bound
#print axioms RecoupledCenter.marked_ratio
#print axioms RecoupledCenter.marked_spherical
#print axioms RecoupledCenter.marked_divisibility
#print axioms FusionTree.SumFrame.by_columns
#print axioms FusionTree.SumFrame.assoc_hom
#print axioms FusionTree.SumFrame.assoc_inv
#print axioms FusionTree.SumFrame.left_hom
#print axioms FusionTree.SumFrame.right_inv
#print axioms FusionTree.present_left
#print axioms FusionTree.present_right
#print axioms FusionTree.Presentations.coherent
#print axioms FusionTree.Exterior.associators
#print axioms FusionTree.Exterior.unitors
#print axioms BraidCoordinates.prepared
#print axioms BraidCoordinates.coherent
#print axioms FusionTree.SumFrame.cup_le
#print axioms FusionTree.SumFrame.eval_le
#print axioms BraidCoordinates.dualBounds
#print axioms FusionTree.SumFrame.mapped_tensor
#print axioms FusionTree.SumFrame.mapped_cup
#print axioms FusionTree.SumFrame.mapped_eval
#print axioms FusionTree.SumFrame.mapped_dual_join
#print axioms FusionTree.Exterior.sums_tensor
#print axioms FusionTree.Exterior.sums_split
#print axioms ExteriorFunctor.change_tensor
#print axioms CentralLift.tensorMap_image
#print axioms CentralLift.neutralMap_image
#print axioms CentralLift.good_tensor
#print axioms CentralLift.good_join
#print axioms CentralLift.steps
#print axioms CentralLift.good_split
#print axioms CentralLift.good_entrance
#print axioms CentralLift.good_exit
#print axioms CentralLift.fitted
#print axioms FusionTree.SumFrame.cross_hom
#print axioms FusionTree.SumFrame.cross_inv
#print axioms FusionTree.SumFrame.twist_word
#print axioms FusionTree.SumFrame.twist_sum
#print axioms FusionTree.SumFrame.mapped_drinfeld
#print axioms BraidCoordinates.crossings
#print axioms BraidCoordinates.twist_leaf
#print axioms BraidCoordinates.twist
#print axioms RecoupledCenter.pivot
#print axioms RecoupledCenter.marked_targets
#print axioms RecoupledCenter.structural_divisibility
#print axioms SourceMark.test_left
#print axioms BlockFrame.half
#print axioms SourceMark.central_of_blocks
#print axioms FusionTree.Presentations.unitSums
#print axioms CentralLift.covers
#print axioms MatrixCrossing.pure
#print axioms ExteriorFunctor.transfer
#print axioms CentralLift.swap_good
#print axioms CentralLift.central
#print axioms CentralLift.structural
#print axioms BraidCoordinates.two_sided
#print axioms SourceMark.realize_sum
#print axioms SourceMark.dual_maps
#print axioms SourceMark.duality_of_blocks
#print axioms SourceMark.dual_of_pairing
#print axioms BraidCoordinates.twist_inv
#print axioms PivotalTransport.turn_compatible
#print axioms PivotalTransport.turn_product
#print axioms FusionTree.SumFrame.two_sided
#print axioms ExteriorFunctor.transfer_cup
#print axioms ExteriorFunctor.transfer_cap
#print axioms CentralLift.pure_cup_le
#print axioms CentralLift.pure_cap_le
#print axioms CentralLift.pure_cup
#print axioms CentralLift.pure_cap
#print axioms CentralLift.dual_pair
#print axioms CentralLift.duality
#print axioms RecoupledCenter.structural_targets
#print axioms RecoupledCenter.braid_spherical
#print axioms RecoupledCenter.braid_bounded
#print axioms RecoupledCenter.all_central_bounds
#print axioms RecoupledCenter.braid_divisibility
#print axioms Orientation.transpose_twice
#print axioms Orientation.compatible_self
#print axioms Orientation.Compatible.both
#print axioms BraidCoordinates.Pairings.normalized
#print axioms Alexander.Place.finite
#print axioms Alexander.Carries.tensor
#print axioms Alexander.Tracked.assoc
#print axioms Alexander.Tracked.braid
#print axioms Alexander.twist_torsion
#print axioms Alexander.exists_color
#print axioms Alexander.Carries.cycle_power
#print axioms Alexander.Framed.framing
#print axioms Alexander.Framed.eigenvalue
#print axioms Alexander.Framed.integral
#print axioms Alexander.close_trace
#print axioms Alexander.Traced.comp
#print axioms Alexander.Traced.tensor
#print axioms Alexander.Traced.integral
#print axioms Alexander.Signs.Witness.closed
#print axioms Alexander.Signs.Witness.cup
#print axioms Alexander.Signs.Witness.cap
#print axioms Alexander.route
#print axioms Alexander.orient_closed
#print axioms BraidCoordinates.Pairings.left_labels
#print axioms BraidCoordinates.Pairings.admits
#print axioms Alexander.integral_links
#print axioms RecoupledCenter.marked_spherical_of_links
#print axioms RecoupledCenter.directed_spherical
#print axioms RecoupledCenter.directed_bounds
#print axioms RecoupledCenter.directed_divisibility
#print axioms Alexander.Family.Maps.comp
#print axioms Alexander.Family.empty
#print axioms Alexander.Operator.Good.scale
#print axioms Alexander.Operator.Good.tensor
#print axioms Alexander.Operator.assoc
#print axioms Alexander.Operator.Good.empty
#print axioms Alexander.output_good
#print axioms Alexander.Operator.positive_braid
#print axioms Alexander.Operator.negative
#print axioms Alexander.switch
#print axioms Alexander.Family.first
#print axioms Alexander.Operator.cap_good
#print axioms Alexander.Operator.cup_good
#print axioms Alexander.Operator.positive_negative
#print axioms Alexander.Operator.pivotal_cap_good
#print axioms Alexander.Operator.Both.dual
#print axioms Alexander.Operator.Generated.both
#print axioms Alexander.Operator.Generated.realize
#print axioms Alexander.Operator.Generated.framing
#print axioms Alexander.Operator.Generated.unframe
#print axioms Alexander.Operator.Pair.compatible
#print axioms Alexander.valid_move
#print axioms Alexander.valid_change
#print axioms Alexander.valid
#print axioms Alexander.directed_closure
#print axioms Alexander.links_of_characters
#print axioms RecoupledCenter.of_characters
#print axioms RecoupledCenter.character_bounded
#print axioms RecoupledCenter.character_bounds
#print axioms RecoupledCenter.character_divisibility
#print axioms RecoupledCenter.characters_of_modular
#print axioms ColoredBraid.simple_iff
#print axioms ColoredBraid.SupportedSpectrum.extend
#print axioms ColoredBraid.SupportedSpectrum.raise
#print axioms ColoredBraid.SupportedSpectrum.detect
#print axioms ColoredBraid.foldColors_split
#print axioms ColoredBraid.supported_of_word
#print axioms ColoredBraid.high_pure_iff
#print axioms Palcoux.proposition41_iff
#print axioms Palcoux.highPure_iff
#print axioms Palcoux.central_bounds_of_highPure
#print axioms ArtinBraid.pure_eq
#print axioms ArtinBraid.scalar_exponent
#print axioms Alexander.twist_level
#print axioms ColoredBraid.double_period
#print axioms ColoredBraid.colored_period
#print axioms ColoredBraid.determinant_period
#print axioms ColoredBraid.finite_determinant
#print axioms ColoredBraid.finite_determinant_subspace
#print axioms integral_of_paired_traces
#print axioms integral_of_conjugation
#print axioms ColoredBraid.adjoint_iff
#print axioms ColoredBraid.block_induction
#print axioms DualBlock.assoc
#print axioms DualBlock.compatible
#print axioms DualBlock.endEquiv_action
#print axioms DiskMap.disk_square
#print axioms DiskMap.columns_action
#print axioms FullFiber.diskEnd_action
#print axioms FullFiber.diskEnd_trace
#print axioms adjointDual_action
#print axioms FullFiber.dualDisk_action
#print axioms FullFiber.diagonal_spectrum_iff
#print axioms Palcoux.diagonalCharacters_iff
#print axioms Palcoux.central_bounds_of_diagonalCharacters
#print axioms Boundary.finite_restriction
#print axioms Boundary.product_slices
#print axioms Boundary.ordered
#print axioms Boundary.colored
#print axioms Boundary.along_of_interval
#print axioms Boundary.class_zero
#print axioms ColoredBraid.Dilation.rigidity_of_intervals
#print axioms FullFiber.diagonal_rigidity
#print axioms BraidPadding.full_pure
#print axioms BraidPadding.around_action
#print axioms BraidPadding.full_balance
#print axioms BraidPadding.DiskTwist.period
#print axioms BraidPadding.colored_twist_period
#print axioms BraidPadding.colored_outer
#print axioms Sphere.ordered_range
#print axioms Sphere.ordered_three
#print axioms Sphere.diagonal_period
#print axioms Sphere.diagonal_outer
#print axioms Sphere.dual_action
#print axioms Sphere.high_vanishing
#print axioms Sphere.parabolic_of_vanishing
#print axioms Constituent.split
#print axioms Constituent.irreducible_of_atom
#print axioms Constituent.eigenvalue_on_atom
#print axioms Constituent.StableSpan.integral
#print axioms Parabolic.retract
#print axioms Parabolic.constituent
#print axioms Sphere.ConfigurationIntegrality
#print axioms Sphere.integral_of_parabolic
#print axioms Sphere.block_rigid
#print axioms Sphere.block_integral
#print axioms Sphere.high_characters
#print axioms Constituent.fixedLift_of_semisimple
#print axioms Constituent.FixedLift.transport
#print axioms Constituent.FixedLift.finite_cover
#print axioms Constituent.semisimple_of_adjoint
#print axioms Sphere.semisimple_of_ordered
#print axioms Sphere.colored_semisimple
#print axioms Sphere.characters_of_geometry
#print axioms Palcoux.OrderedGeometry
#print axioms Palcoux.proposition41_of_geometry
#print axioms Palcoux.central_bounds_of_geometry
#print axioms Sphere.Four.generate
#print axioms Sphere.Four.pair_period
#print axioms Boundary.primitive_eq
#print axioms Boundary.primitive_annihilates
#print axioms Sphere.Four.gap_criterion
#print axioms Sphere.Four.interval_embedding
#print axioms Constituent.project_commutant
#print axioms Sphere.Four.normalization
#print axioms Sphere.Four.Normalization.period_criterion
#print axioms Sphere.Four.Normalization.period_natural
#print axioms Sphere.Four.Normalization.constant
#print axioms Sphere.Four.Normalization.endpoints
#print axioms Sphere.Four.Normalization.centralizer
#print axioms Disk.single
#print axioms Disk.System.tensor
#print axioms Disk.System.descend_covector
#print axioms Disk.System.descent
#print axioms Disk.System.constant_column
#print axioms Boundary.factor_semisimple
#print axioms Boundary.Detects.slice_semisimple
#print axioms Sphere.Four.Normalization.primitives
#print axioms Sphere.Four.coordinates
#print axioms ColoredBraid.Dilation.project_natural
#print axioms ColoredBraid.Dilation.project_stable
#print axioms ColoredBraid.Dilation.scale_separate
#print axioms ColoredBraid.Dilation.LocalPeriod.extend
#print axioms ColoredBraid.Dilation.Chart.coordinates
#print axioms ColoredBraid.Dilation.hasPeriods_of_matching
#print axioms Sphere.ordered_of_matching
#print axioms Palcoux.orderedGeometry_of_matching
#print axioms Palcoux.central_bounds_of_matching
#print axioms Disk.twist_middle
#print axioms Disk.twist_first
#print axioms Disk.slot_factor
#print axioms Disk.slot_scale
#print axioms Disk.fourChains_degree
#print axioms Disk.fourChains_factor
#print axioms Disk.fourPieces_degree
#print axioms Disk.chart
#print axioms Disk.match_pieces
#print axioms Disk.Assembly.pairing
#print axioms Disk.assembly
#print axioms Disk.joint_parts
#print axioms Disk.represent
#print axioms Disk.points_span
#print axioms Disk.Assembly.covector
#print axioms Disk.testFour
#print axioms Disk.testFive
#print axioms Disk.assembleFour
#print axioms Disk.inclusion_scale
#print axioms Disk.test_separate
#print axioms Disk.product_face
#print axioms Disk.right_face
#print axioms Disk.cyclic_face
#print axioms Disk.boundary_five
#print axioms Disk.pentagon_iff
#print axioms Disk.localPeriod
#print axioms Disk.matching
#print axioms Sphere.matching_of_finite
#print axioms Palcoux.matching_of_finite_disks
#print axioms Palcoux.central_bounds_of_finite_disks
#print axioms Sphere.Four.quotient_zero
#print axioms Disk.middle_fixed
#print axioms Disk.first_fixed
#print axioms Disk.Attachment.value_eq
#print axioms Disk.Attachment.separate
#print axioms Boundary.Coordinates.changePath
#print axioms Disk.Table.choices
#print axioms Disk.Table.onDisks
#print axioms Disk.Table.separate
#print axioms Disk.Table.periods
#print axioms Sphere.ordered_of_tables
#print axioms Palcoux.central_bounds_of_attachments
#print axioms Disk.empty_slot
#print axioms Disk.change4
#print axioms Disk.cancel0
#print axioms Disk.cancel1
#print axioms Disk.cancel2
#print axioms Disk.cancel3
#print axioms Disk.cut
#print axioms Disk.pentagon_of_positive
#print axioms Disk.cyclic_of_positive
#print axioms Disk.Table.coherent_of_chambers
#print axioms Disk.disk_order
#print axioms Disk.coordinates
#print axioms Disk.model_action
#print axioms Disk.match_front
#print axioms Disk.match_back
#print axioms Disk.front_action
#print axioms Disk.back_action
#print axioms Disk.coordinates_action
#print axioms Disk.realizes_four
#print axioms Disk.internal_of_disjoint
#print axioms Disk.layouts
#print axioms Disk.full_block
#print axioms Disk.suffix_action
#print axioms Disk.zero_action
#print axioms Disk.one_action
#print axioms Disk.around_commutes
#print axioms Disk.full_central
#print axioms Disk.zero_inside
#print axioms Disk.one_inside
#print axioms Disk.Endpoints.disjoint
#print axioms Disk.endpoint_zero
#print axioms Disk.endpoint_one
#print axioms Disk.attachment
#print axioms Disk.active_order
#print axioms Disk.fromPaths
#print axioms Sphere.diagonalTable
#print axioms Sphere.table_of_paths
#print axioms Palcoux.central_bounds_of_paths
#print axioms Sphere.Four.Triangle.disk_power
#print axioms Sphere.Four.Triangle.kill
#print axioms Sphere.Four.hom_of_triangle
#print axioms Sphere.projection_period
#print axioms Sphere.Four.third_period
#print axioms Sphere.Four.triangle_iff
#print axioms Disk.cycle_power
#print axioms Disk.back_twist
#print axioms Disk.zero_twist
#print axioms Disk.one_twist
#print axioms Disk.zero_period
#print axioms Disk.one_period
#print axioms Disk.unique_slice_iff
#print axioms Disk.Intervals.slide
#print axioms Disk.Intervals.nested
#print axioms Disk.Intervals.residual_slide
#print axioms Disk.Intervals.overlap
#print axioms Disk.interval_twist
#print axioms Disk.pair_product
#print axioms Disk.TwistProduct.period
#print axioms Disk.product_period
#print axioms Disk.unique_slice
#print axioms Disk.slice_endpoints
#print axioms Disk.Order.compare
#print axioms Disk.reorder
#print axioms Disk.slice_conjugate
#print axioms Disk.standard_conjugate
#print axioms Disk.allSlices_iff
#print axioms Boundary.add_frame
#print axioms Boundary.adjust_pair_iff
#print axioms Sphere.Four.Frames.lift
#print axioms Sphere.Four.Frames.trivial_iff
#print axioms Disk.turns_central
#print axioms Disk.spin_frames
#print axioms Disk.framed_iff
#print axioms Disk.all_frames_iff
#print axioms Boundary.finite_semisimple
#print axioms Boundary.graph_semisimple
#print axioms Sphere.Four.Frames.semisimple_iff
#print axioms Boundary.conjugate_semisimple
#print axioms Disk.TreeComparison.detects
#print axioms Disk.TreeComparison.semisimple
#print axioms Disk.standardDisks
#print axioms Disk.normalizations
#print axioms Disk.restrict_trivial
#print axioms Sphere.high_of_disks
#print axioms Palcoux.proposition41_of_disks
#print axioms Palcoux.central_bounds_of_disks
#print axioms Disk.Intervals.right_exchange
#print axioms Disk.Intervals.left_exchange
#print axioms Disk.pure_intervals
#print axioms Disk.pure_away
#print axioms Disk.Cuts.root
#print axioms Disk.Cuts.root_vanishing
#print axioms Disk.Cuts.separated
#print axioms Disk.Cuts.boundary_trivial
#print axioms Disk.Cuts.four
#print axioms Disk.Cuts.small
#print axioms Disk.Cuts.shift_loop
#print axioms Disk.Cuts.positions
#print axioms Disk.Cuts.pairs_iff
#print axioms Boundary.common_primitive
#print axioms Boundary.product_lift
#print axioms Disk.Cuts.induction_on_cuts
#print axioms Disk.Cuts.detect
#print axioms Sphere.Four.semisimple_of_central
#print axioms Disk.Cuts.Semisimple.ordered
#print axioms Disk.Cuts.Semisimple.slices
#print axioms Sphere.disks_of_cuts
#print axioms Palcoux.central_bounds_of_cuts
#print axioms Disk.Layout.assoc
#print axioms Disk.Slots.cut_assemble
#print axioms Disk.Layout.suffix
#print axioms Disk.Layout.Acts.front
#print axioms Disk.Slots.turn_acts
#print axioms Disk.Slots.act_of_offsets
#print axioms Disk.Slots.offsets_of_turn
#print axioms Disk.Slots.partition
#print axioms Disk.Slots.mem_points_iff
#print axioms Boundary.split_on_generators
#print axioms Disk.Layout.dual_interval
#print axioms Disk.Slots.packed_semisimple
#print axioms Disk.Cuts.last_cut
#print axioms Disk.Slots.all_cuts
#print axioms Boundary.SplitFamily.subspace
#print axioms Disk.Slots.natural_cut
#print axioms Disk.Slots.natural_turn
#print axioms Disk.Slots.retract
#print axioms Disk.Slots.of_constant
#print axioms Disk.Slots.repeated_splitting
#print axioms Boundary.SplitFamily.of_weights
#print axioms Disk.Slots.resolution
#print axioms Disk.Slots.cover
#print axioms Disk.Slots.Axis.split
#print axioms Disk.Slots.Axis.weight
#print axioms Disk.Slots.compare
#print axioms Disk.Slots.compare_dual
#print axioms Disk.Slots.of_plain
#print axioms Boundary.of_split_on_generators
#print axioms Disk.Slots.flat_action
#print axioms Disk.Slots.uniform_full
#print axioms Disk.Slots.plain_acts
#print axioms Disk.Slots.transfer_dual
#print axioms Disk.Slots.plain_split
#print axioms Boundary.dual_semisimple
#print axioms Disk.Slots.all_outputs
#print axioms Disk.Slots.repeated_of_pure
#print axioms Disk.Slots.cuts_of_pure
#print axioms Sphere.semisimple_of_pure
#print axioms Sphere.cuts_of_pure
#print axioms Palcoux.central_bounds_of_pure_geometry
#print axioms Boundary.normal_restriction
#print axioms Disk.Slots.braid_iff_pure
#print axioms Disk.Slots.reverse_splitting
#print axioms Boundary.tensor_semisimple
#print axioms DiskMap.power_square
#print axioms Disk.Slots.by_retract
#print axioms DiskMap.onPairs_action
#print axioms DiskMap.pair_retract
#print axioms DiskMap.product_splitting
#print axioms Palcoux.pure_of_braid
#print axioms Palcoux.central_bounds_of_braid_geometry
#print axioms Disk.crossing_cup
#print axioms Disk.rotate_free
#print axioms Disk.rotate_last_free
#print axioms Disk.twist_part
#print axioms Disk.Spelling.out_multiply
#print axioms Disk.Spelling.cycle_shift
#print axioms Disk.Spelling.edge0_desc
#print axioms Disk.Spelling.edge1_desc
#print axioms Disk.Spelling.edge2_desc
#print axioms Disk.Spelling.edge3_desc
#print axioms Disk.Spelling.edge4_desc
#print axioms Disk.Spelling.cyclic_iff
#print axioms Disk.Spelling.pentagon_iff
#print axioms Disk.Spelling.align_out
#print axioms Disk.Entry.evaluate
#print axioms Disk.raw_samples
#print axioms Disk.word_relations_iff
#print axioms Sphere.Four.joint
#print axioms Sphere.Four.symmetric_joint
#print axioms Sphere.Four.reverse_period
#print axioms Sphere.Four.exchange_periods
#print axioms Sphere.Four.mean_cocycle
#print axioms Sphere.Four.FrameProjection.affine
#print axioms Sphere.Four.framed_periods
#print axioms Disk.reversible
#print axioms Disk.cyclic_of_paths
#print axioms Disk.cyclic_choices
#print axioms Disk.Intervals.pass_step
#print axioms Disk.Intervals.cross_twist
#print axioms Disk.Intervals.complementary
#print axioms Disk.sphere_complement
#print axioms Disk.colored_congr
#print axioms Disk.Motion.comp
#print axioms Disk.pass_action
#print axioms Disk.cross_action
#print axioms Disk.associate_action
#print axioms Disk.turn_action
#print axioms Disk.Motion.transport
#print axioms Disk.rotate_disks
#print axioms Disk.standard_input
#print axioms Disk.standard_paths
#print axioms Disk.standard_cyclic
#print axioms Disk.alternate_standard
#print axioms Disk.align_action
#print axioms Disk.Reads
#print axioms Disk.FiveCuts
#print axioms Disk.FivePeriods
#print axioms Disk.Links.after
#print axioms Disk.Panel.reads
#print axioms Disk.join_action
#print axioms Disk.Spelling.panel0
#print axioms Disk.Spelling.panel1
#print axioms Disk.Spelling.panel2
#print axioms Disk.Spelling.panel3
#print axioms Disk.Spelling.panel4
#print axioms Disk.pentagon_of_cuts
#print axioms Disk.relations_of_five
#print axioms Sphere.coherent_of_five
#print axioms Palcoux.central_bounds_of_five_cuts
#print axioms Disk.Reads.correction
#print axioms Disk.Reads.step
#print axioms Disk.telescoping
#print axioms Disk.basisTest_iff
#print axioms Disk.Cuts.conjugate_loops
#print axioms Disk.cutTests_iff
#print axioms Disk.fivePeriods_iff_tests
#print axioms Disk.readAt_unique
#print axioms Disk.reads_iff_entry
#print axioms Sphere.Four.normalize_range
#print axioms Hodge.Integral.add
#print axioms Hodge.Interval.primitives
#print axioms Hodge.Interval.normalization
#print axioms Hodge.Sections.exchange
#print axioms Hodge.average_affine
#print axioms Hodge.Pullbacks.compare
#print axioms Hodge.Gluing.transport
#print axioms Hodge.adapt
#print axioms Hodge.Adapted.read
#print axioms Hodge.Polygon.cancel
#print axioms Hodge.five_of_canonical
#print axioms External.PureBraids
#print axioms External.CanonicalSection
#print axioms External.NormalizedBoundary
#print axioms External.boundary_injection
#print axioms Sphere.high_of_godfard
#print axioms Palcoux.proposition41_of_godfard
#print axioms Disk.Cuts.reorder_surjective
#print axioms Disk.Cuts.chartMap_semisimple
#print axioms Hodge.Packets.triangle
#print axioms Hodge.Packets.endpoints
#print axioms External.OrderedForms
#print axioms Hodge.OnEdge.restrict_value
#print axioms Hodge.OnEdge.transport
#print axioms Hodge.five_of_ordered
#print axioms Disk.Cuts.orderedMoving_map
#print axioms Disk.Cuts.ordered_split_map
#print axioms External.OrderedBoundary
#print axioms External.OrderedBoundary.colored
#print axioms Sphere.high_of_ordered
#print axioms Palcoux.proposition41_of_ordered
#print axioms External.Periodic.mul
#print axioms External.periodic_product
#print axioms External.Peripheral
#print axioms External.Peripheral.finiteOrder
#print axioms External.traceZero
#print axioms External.parabolic_traceZero
#print axioms External.restrictH1_apply
#print axioms External.localKernel
#print axioms External.Peripheral.rigid_traceZero
#print axioms External.Periodic.quasiUnipotent
#print axioms External.Periodic.traceZero
#print axioms External.Compactification
#print axioms External.IntegralModel
#print axioms External.IntegralModel.stableSpan
#print axioms External.RigidIntegrality
#print axioms External.EsnaultGroechenig
#print axioms External.configuration
#print axioms Palcoux.proposition41_of_references
#print axioms Palcoux.central_bounds_of_references
#print axioms Palcoux.divisibility_of_references
#print axioms Palcoux.squared_iff_positive_root
#print axioms Palcoux.theorem11_of_references
#print axioms PathGeometry.Fills.homotopic
#print axioms PathGeometry.comparison
#print axioms PathGeometry.component_restriction
#print axioms PathGeometry.joint_of_walks
#print axioms PathGeometry.ThreeCuts.detect
#print axioms PathGeometry.corner_exists
#print axioms PathGeometry.Corner.generate
#print axioms PathGeometry.Corner.joint
#print axioms PathGeometry.CornerCharts.boundary
#print axioms Palcoux.theorem11_of_corners
#print axioms External.Chord.Defect.Primitive.one_short
#print axioms External.Chord.Defect.Primitive.test
#print axioms External.Chord.Defect.embedding
#print axioms External.Chord.Defect.dimension
#print axioms External.Chord.Defect.Section.disjoint
#print axioms External.Chord.Defect.Section.sum_bound
#print axioms External.Chord.Defect.omission_bound
#print axioms External.Chord.Defect.enough_fixed
#print axioms External.Chord.PacketTest.cyclic_of_steps
#print axioms External.Chord.PacketTest.cyclic
#print axioms External.Chord.PacketTest.independent
#print axioms External.Chord.PacketTest.localized
#print axioms External.Chord.PacketTest.bound
#print axioms External.Chord.PacketTest.motion_bounds
#print axioms External.Chord.PacketTest.subspace_bound
#print axioms External.Chord.PacketTest.minimal
#print axioms External.Chord.PacketTest.detect_small
#print axioms External.Chord.PacketTest.common_motion
#print axioms External.Chord.PacketTest.common_bound
#print axioms External.Chord.PacketTest.range_le
#print axioms External.Chord.PacketTest.total_lower
#print axioms External.Chord.PacketTest.total_upper
#print axioms External.Chord.PacketTest.strict
#print axioms External.Chord.PacketTest.necessary
#print axioms External.Chord.PacketTest.first_bound
#print axioms External.Chord.PacketTest.constituent_bound
#print axioms External.Chord.PacketTest.detect
#print axioms External.Chord.PacketTest.detect_first
#print axioms External.Chord.PacketTest.values_le
#print axioms External.Chord.PacketTest.into_local
#print axioms External.Chord.PacketTest.fst_inj
#print axioms External.Chord.PacketTest.snd_onto
#print axioms External.Chord.PacketTest.rank_gap
#print axioms External.Chord.PacketTest.detect_equations
#print axioms External.Chord.PacketTest.strict_values
#print axioms External.AffineImage.inf_supports_ss
#print axioms External.AffineImage.ambient_support
#print axioms External.AffineImage.copies_ss
#print axioms External.AffineImage.test_coordinates
#print axioms External.AffineImage.simultaneous
#print axioms External.Chord.PacketTest.propagate
#print axioms External.Chord.PacketTest.independent_packet
#print axioms External.Chord.PacketTest.family_zero
#print axioms External.Chord.PacketTest.family_lift
#print axioms External.Chord.PacketTest.equivariant
#print axioms External.Chord.PacketTest.onto_simple
#print axioms External.Chord.PacketTest.projected
#print axioms External.Chord.PacketTest.projected_bound
#print axioms External.Chord.PacketTest.count_deletions
#print axioms External.Chord.PacketTest.rank_upper
#print axioms External.Chord.PacketTest.loss_bound
#print axioms External.Chord.PacketTest.weighted
#print axioms External.Chord.PacketTest.weighted_dimension
#print axioms External.Chord.PacketTest.enough_quotients
#print axioms External.Chord.PacketTest.detect_constituent
#print axioms External.Chord.PacketTest.on_packet
#print axioms External.Chord.PacketTest.canLift_of_onto
#print axioms External.Chord.PacketTest.canLift_of_semisimple
#print axioms External.Chord.PacketTest.projected_of_lift
#print axioms External.Chord.PacketTest.bound_of_lift
#print axioms External.Chord.PacketTest.semisimple_bound
#print axioms External.Chord.PacketTest.commutant_bound
#print axioms External.Chord.PacketTest.enough_values
#print axioms External.Chord.PacketTest.detect_commutant
#print axioms External.Chord.PacketTest.projected_formula
#print axioms External.Chord.PacketTest.crossed
#print axioms External.Chord.PacketTest.difference_value
#print axioms External.Chord.PacketTest.push_global
#print axioms External.Chord.PacketTest.global_tail
#print axioms External.Chord.PacketTest.projected_tail
#print axioms External.Chord.PacketTest.tail_bound
#print axioms External.Chord.PacketTest.enough_tail
#print axioms External.Chord.PacketTest.detect_tail
#print axioms External.Chord.PacketTest.EnoughTail.basic
#print axioms External.Chord.PacketTest.common_pair
#print axioms External.Chord.PacketTest.with_frame
#print axioms External.Chord.PacketTest.frames_local
#print axioms External.Chord.PacketTest.separate_projection
#print axioms External.Chord.PacketTest.has_frames
#print axioms External.Chord.PacketTest.frame_bound
#print axioms External.Chord.PacketTest.enough_frames
#print axioms External.Chord.PacketTest.span_le_tail
#print axioms External.Chord.PacketTest.HasFrames.enough
#print axioms External.Chord.PacketTest.EnoughFrames.tail
#print axioms External.Chord.PacketTest.Separates.excludes
#print axioms External.Chord.PacketTest.pencil
#print axioms External.Chord.PacketTest.sample
#print axioms External.Chord.PacketTest.grid_iff
#print axioms External.Chord.PacketTest.face_representatives
#print axioms External.Chord.PacketTest.detect_grid
#print axioms External.Chord.Defect.Section.error_injective
#print axioms External.Chord.Defect.Section.both_short
#print axioms External.Chord.Defect.Section.lands
#print axioms External.Chord.Defect.refined_bound
#print axioms External.Chord.Defect.refined_sum
#print axioms External.Chord.Defect.pair_bound
#print axioms External.Chord.Defect.split_bound
#print axioms External.Chord.Defect.strict_splits
#print axioms External.Chord.Defect.neighbor_images
#print axioms External.Chord.Defect.NeighborImages.pair
#print axioms External.Chord.PacketTest.shifts_le
#print axioms External.Chord.PacketTest.bridges_down
#print axioms External.Chord.PacketTest.bridge_mem
#print axioms External.Chord.PacketTest.bridge_embedding
#print axioms External.Chord.PacketTest.triangle_bound
#print axioms External.Chord.PacketTest.triangle_tests
#print axioms External.Chord.PacketTest.detect_triangle
#print axioms External.Chord.PacketTest.triangle_collapse
#print axioms External.Chord.PacketTest.fixed_distributes
#print axioms External.Chord.PacketTest.detect_distributive
#print axioms External.Chord.PacketTest.detect_two_stable
#print axioms External.Chord.PacketTest.invariant_average
#print axioms External.Chord.PacketTest.around_commuting
#print axioms External.Chord.PacketTest.around_matrix
#print axioms External.Chord.PacketTest.matrix_average
#print axioms External.Chord.PacketTest.exclusive_part
#print axioms External.Chord.PacketTest.packet_split
#print axioms External.Chord.PacketTest.sides
#print axioms External.Chord.PacketTest.split_solution
#print axioms External.Chord.PacketTest.sector_embedding
#print axioms External.Chord.PacketTest.sector_rank
#print axioms External.Chord.PacketTest.sector_bound
#print axioms External.Chord.PacketTest.different_fans
#print axioms External.Chord.PacketTest.sector_tests
#print axioms External.Chord.PacketTest.detect_equal_fixed
#print axioms External.Chord.PacketTest.detect_sector
#print axioms External.Chord.PacketTest.single_bound
#print axioms External.Chord.PacketTest.usable_tests
#print axioms External.Chord.PacketTest.detect_single
#print axioms External.Chord.PacketTest.direct_bound
#print axioms External.Chord.PacketTest.direct_ne
#print axioms External.Chord.PacketTest.detect_adjustable
#print axioms External.Chord.PacketTest.frame_of_pair
#print axioms External.Chord.PacketTest.crossing_pair
#print axioms External.Chord.PacketTest.crossing_rank
#print axioms External.Chord.PacketTest.fan_value
#print axioms External.Chord.PacketTest.with_shared
#print axioms External.Chord.PacketTest.shared_embedding
#print axioms External.Chord.PacketTest.shared_rank
#print axioms External.Chord.PacketTest.shared_bound
#print axioms External.Chord.PacketTest.shared_single
#print axioms External.Chord.PacketTest.shared_direct
#print axioms External.Chord.PacketTest.product_bound
#print axioms External.Chord.PacketTest.detect_product
#print axioms External.Chord.PacketTest.detect_shared
#print axioms External.Chord.PacketTest.image_dimension
#print axioms External.Chord.PacketTest.keep_fixed
#print axioms External.Chord.PacketTest.crossing_images
#print axioms External.Chord.PacketTest.image_sum_le
#print axioms External.Chord.PacketTest.triple_bound
#print axioms External.Chord.PacketTest.triple_of_span
#print axioms External.Chord.PacketTest.shared_of_collapse
#print axioms External.Chord.PacketTest.shared_excludes
#print axioms External.Chord.PacketTest.has_shared
#print axioms External.Chord.PacketTest.detect_patching
#print axioms External.Chord.PacketTest.shared_grid_iff
#print axioms External.Chord.PacketTest.shared_lifts
#print axioms External.Chord.PacketTest.overlap_iff
#print axioms External.Chord.PacketTest.omissions_in_range
#print axioms External.Chord.PacketTest.graph_in_range
#print axioms External.Chord.PacketTest.endpoints_rank
#print axioms External.Chord.PacketTest.overlap_count
#print axioms External.Chord.PacketTest.separate_shift
#print axioms External.Chord.PacketTest.separating_section
#print axioms External.Chord.PacketTest.correctable_bound
#print axioms External.Chord.PacketTest.overlap_cost
#print axioms External.Chord.PacketTest.overlap_bound
#print axioms External.Chord.PacketTest.overlap_lower
#print axioms External.Chord.PacketTest.triple_of_overlap
#print axioms External.Chord.PacketTest.separating_range
#print axioms External.Chord.PacketTest.separating_inside
#print axioms External.Chord.PacketTest.separating_overlap
#print axioms External.Chord.PacketTest.forced_overlap
#print axioms External.Chord.PacketTest.detect_overlap
#print axioms External.Chord.PacketTest.TwoGenerators.away
#print axioms External.Chord.PacketTest.TwoGenerators.harmonic
#print axioms External.Chord.PacketTest.TwoGenerators.no_drift
#print axioms External.Chord.PacketTest.TwoGenerators.split
#print axioms External.Chord.PacketTest.crossing_stable
#print axioms External.Chord.PacketTest.span_of_bounded_crossing
#print axioms External.Chord.PacketTest.infinite_of_unbounded
#print axioms External.Chord.PacketTest.triple_of_bounded
#print axioms External.Chord.PacketTest.tight_unbounded
#print axioms External.Chord.PacketTest.tight_equalities
#print axioms External.Chord.PacketTest.detect_bounded_crossing
#print axioms External.Chord.PacketTest.shear_powers
#print axioms External.Chord.PacketTest.shear_infinite
#print axioms External.Chord.PacketTest.line_shear
#print axioms External.Chord.PacketTest.crossing_shear
#print axioms External.Chord.PacketTest.HasShear.infinite
#print axioms External.Chord.PacketTest.detect_commutator
#print axioms External.Chord.PacketTest.opposite_move
#print axioms External.Chord.PacketTest.fills_shared
#print axioms External.Chord.PacketTest.fills_step
#print axioms External.Chord.PacketTest.affine_fixed
#print axioms External.Chord.PacketTest.side_action
#print axioms External.Chord.PacketTest.fills_neighbors
#print axioms External.Chord.PacketTest.escape_of_fills
#print axioms External.Chord.PacketTest.crossing_escape
#print axioms External.Chord.PacketTest.Mixes.repeated
#print axioms External.Chord.PacketTest.eigen_escape
#print axioms External.Chord.PacketTest.three_packets
#print axioms External.Chord.PacketTest.crossing_mixing
#print axioms External.Chord.PacketTest.detect_simple_spectrum
#print axioms External.Chord.PacketTest.side_linear
#print axioms External.Chord.PacketTest.exchange_intertwines
#print axioms External.Chord.PacketTest.product_period
#print axioms External.Chord.PacketTest.exchange_separates
#print axioms External.Chord.PacketTest.crossing_spectrum
#print axioms External.Chord.PacketTest.mem_slice
#print axioms External.Chord.PacketTest.empty_le_sliceKernel
#print axioms External.Chord.PacketTest.slice_dim
#print axioms External.Chord.PacketTest.slice_count
#print axioms External.Chord.PacketTest.slice_bound
#print axioms External.Chord.PacketTest.slice_tests
#print axioms External.Chord.PacketTest.slice_mono
#print axioms External.Chord.PacketTest.stationary_count
#print axioms External.Chord.PacketTest.interior_card
#print axioms External.Chord.PacketTest.sector_values
#print axioms External.Chord.PacketTest.sector_in_slice
#print axioms External.Chord.PacketTest.sector_endpoints
#print axioms External.Chord.PacketTest.exchangeSector_eq
#print axioms External.Chord.PacketTest.exchange_sector_rank
#print axioms External.Chord.PacketTest.sector_bounds
#print axioms External.Chord.PacketTest.slice_faithful
#print axioms External.Chord.PacketTest.slice_intersection
#print axioms External.Chord.PacketTest.stationary_endpoints
#print axioms External.Chord.PacketTest.joint_sector_rank
#print axioms External.Chord.PacketTest.joint_sectors
#print axioms External.Chord.PacketTest.sector_identity
#print axioms External.Chord.PacketTest.detect_exchange_sectors
#print axioms External.Chord.PacketTest.detect_fixed_sector
#print axioms External.Chord.PacketTest.split_endomorphism
#print axioms External.Chord.PacketTest.trace_partner
#print axioms External.Chord.PacketTest.periodic_semisimple
#print axioms External.Chord.PacketTest.weight_orthogonal
#print axioms External.Chord.PacketTest.weight_partner
#print axioms External.Chord.PacketTest.weight_le
#print axioms External.Chord.PacketTest.reciprocal_rank
#print axioms External.Chord.PacketTest.weight_sum
#print axioms External.Chord.PacketTest.all_weights
#print axioms External.Chord.PacketTest.periodic_rank
#print axioms External.Chord.PacketTest.packet_equivariant
#print axioms External.Chord.PacketTest.preserves_commutant
#print axioms External.Chord.PacketTest.packet_pair_invariant
#print axioms External.Chord.PacketTest.packet_pair_perfect
#print axioms External.Chord.PacketTest.conjugate_fixed
#print axioms External.Chord.PacketTest.sector_separates
#print axioms External.Chord.PacketTest.sector_as_weight
#print axioms External.Chord.PacketTest.sector_reciprocal
#print axioms External.Chord.PacketTest.sector_total
#print axioms External.Chord.PacketTest.exchange_excess
#print axioms External.Chord.PacketTest.sector_limit
#print axioms External.Chord.PacketTest.total_limit
#print axioms External.Chord.PacketTest.reciprocal_tests
#print axioms External.Chord.PacketTest.detect_reciprocal
#print axioms External.Chord.PacketTest.invariant_trace
#print axioms External.Chord.PacketTest.trace_on_action
#print axioms External.Chord.PacketTest.preserve_correction
#print axioms External.Chord.PacketTest.trace_correction
#print axioms External.Chord.PacketTest.fixedMaps_le
#print axioms External.Chord.PacketTest.fixedMaps_rank
#print axioms External.Chord.PacketTest.collapse_of_trace_grid
#print axioms External.Chord.PacketTest.trace_grid_iff
#print axioms External.Chord.PacketTest.fan_family
#print axioms External.Chord.PacketTest.fan_table_iff
#print axioms External.Chord.PacketTest.detect_fan_table
#print axioms External.Chord.PacketTest.crossing_tests
#print axioms External.Chord.PacketTest.grid_correction
#print axioms External.Chord.PacketTest.away_twist
#print axioms External.Chord.PacketTest.away_motion
#print axioms External.Chord.PacketTest.seam_iff
#print axioms External.Chord.PacketTest.seamFixed_iff
#print axioms External.Chord.PacketTest.away_fixes
#print axioms External.Chord.PacketTest.omission_fixed
#print axioms External.Chord.PacketTest.seam_commute
#print axioms External.Chord.PacketTest.seam_uncrossed
#print axioms External.Chord.PacketTest.seam_crossed
#print axioms External.Chord.PacketTest.crossed_transport
#print axioms External.Chord.PacketTest.invariantsOn_iff
#print axioms External.Chord.PacketTest.overlap_error
#print axioms External.Chord.PacketTest.omission_mem
#print axioms External.Chord.PacketTest.error_independent
#print axioms External.Chord.PacketTest.error_family
#print axioms External.Chord.PacketTest.ErrorIndependent.injects
#print axioms External.Chord.PacketTest.error_rank
#print axioms External.Chord.PacketTest.error_span_rank
#print axioms External.Chord.PacketTest.error_action
#print axioms External.Chord.PacketTest.evaluates_fixed
#print axioms External.Chord.PacketTest.seam_rank
#print axioms External.Chord.PacketTest.error_operator_rank
#print axioms External.Chord.PacketTest.error_word
#print axioms External.Chord.PacketTest.word_rank
#print axioms External.Chord.PacketTest.detect_word
#print axioms External.Chord.PacketTest.incident_twist
#print axioms External.Chord.PacketTest.incident_motion
#print axioms External.Chord.PacketTest.two_subgroups
#print axioms External.Chord.PacketTest.incident_point
#print axioms External.Chord.PacketTest.incident_primitive
#print axioms External.Chord.PacketTest.fixed_difference
#print axioms External.Chord.PacketTest.translated_difference
#print axioms External.Chord.PacketTest.away_primitive
#print axioms External.Chord.PacketTest.error_formula
#print axioms External.Chord.PacketTest.parameter_mem
#print axioms External.Chord.PacketTest.glue_iff
#print axioms External.Chord.PacketTest.strict_parameters
#print axioms External.Chord.PacketTest.detect_parameters
#print axioms External.Chord.PacketTest.parameter_family
#print axioms External.Chord.PacketTest.common_parameter
#print axioms External.Chord.PacketTest.detect_no_parameter
#print axioms External.Chord.PacketTest.error_tests
#print axioms External.Chord.PacketTest.matched_le
#print axioms External.Chord.PacketTest.global_matched
#print axioms External.Chord.PacketTest.matching_error
#print axioms External.Chord.PacketTest.with_matched
#print axioms External.Chord.PacketTest.HasMatched.shared
#print axioms External.Chord.PacketTest.has_matched
#print axioms External.Chord.PacketTest.matched_rank_le
#print axioms External.Chord.PacketTest.matched_table_iff
#print axioms External.Chord.PacketTest.matched_of_fan
#print axioms External.Chord.PacketTest.detect_matched
#print axioms External.Chord.PacketTest.fan_tests
#print axioms External.Chord.Defect.matrix_detection
#print axioms PathGeometry.TwoCharts.joint
#print axioms PathGeometry.branch_face
#print axioms PathGeometry.BranchFour.charts
#print axioms PathGeometry.TransverseCurves.incidence
#print axioms PathGeometry.IncidenceTests.boundary
#print axioms Palcoux.theorem11_of_incidence
#print axioms PathGeometry.PacketPatching.incidence
#print axioms Palcoux.theorem11_of_packet_patching
#print axioms PathGeometry.fan_patching_iff
#print axioms Palcoux.theorem11_of_fan_tables
#print axioms PathGeometry.FanTablePatching.matched
#print axioms PathGeometry.MatchedPatching.incidence
#print axioms Palcoux.theorem11_of_matched_tables
#print axioms External.Chord.PacketTest.local_incident_point
#print axioms External.Chord.PacketTest.local_incident_primitive
#print axioms External.Chord.PacketTest.endpoint_append
#print axioms External.Chord.PacketTest.endpoint_cons
#print axioms External.Chord.PacketTest.read_word
#print axioms External.Chord.PacketTest.period_append
#print axioms External.Chord.PacketTest.shift_class
#print axioms External.Chord.PacketTest.shift_fixed
#print axioms External.Chord.PacketTest.offset_eq
#print axioms External.Chord.PacketTest.period_eq
#print axioms External.Chord.PacketTest.charts_of_period
#print axioms External.Chord.PacketTest.row_iff
#print axioms External.Chord.PacketTest.face_parameters_iff
#print axioms External.Chord.PacketTest.word_parameters_iff
#print axioms External.Chord.PacketTest.period_relation
#print axioms External.Chord.PacketTest.period_congr
#print axioms External.Chord.PacketTest.relation_realization
#print axioms External.Chord.PacketTest.word_realization
#print axioms External.Chord.PacketTest.read_period
#print axioms External.Chord.PacketTest.read_local
#print axioms External.Chord.PacketTest.write_period
#print axioms External.Chord.PacketTest.wordClass_zero
#print axioms External.Chord.PacketTest.normalize_local
#print axioms External.Chord.PacketTest.wordClass_onto
#print axioms External.Chord.PacketTest.word_detection_iff
#print axioms External.Chord.PacketTest.adjustments_le
#print axioms External.Chord.PacketTest.kernel_wordClass
#print axioms External.Chord.PacketTest.word_dimension
#print axioms External.Chord.PacketTest.equal_parameters_iff
#print axioms External.Chord.PacketTest.select_constraints
#print axioms External.Chord.PacketTest.select_system
#print axioms External.Chord.PacketTest.entries_iff
#print axioms External.Chord.PacketTest.entries_projection
#print axioms External.Chord.PacketTest.word_le_tested
#print axioms External.Chord.PacketTest.compress_words
#print axioms External.Chord.PacketTest.word_certificate_iff
#print axioms External.Chord.PacketTest.factor_through
#print axioms External.Chord.PacketTest.tested_iff
#print axioms External.Chord.PacketTest.elimination_iff
#print axioms External.Chord.PacketTest.select_polynomials
#print axioms External.Chord.PacketTest.row_cons
#print axioms External.Chord.PacketTest.coordinate_expansion
#print axioms External.Chord.PacketTest.specialize_row
#print axioms External.Chord.PacketTest.uniform_face
#print axioms External.Chord.PacketTest.uniform_lists
#print axioms External.Chord.PacketTest.finite_keys
#print axioms External.Chord.PacketTest.reorder_by_pure
#print axioms External.Chord.PacketTest.cut_conjugate
#print axioms External.Chord.PacketTest.face_transport
#print axioms External.Chord.PacketTest.uniform_full_words
#print axioms External.Chord.PacketTest.uniform_full_detection
#print axioms External.Chord.PacketTest.matrix_certificate_iff
#print axioms PathGeometry.WordTests.boundary
#print axioms PathGeometry.word_tests_iff
#print axioms Palcoux.theorem11_of_word_certificates
#print axioms External.Chord.PacketTest.stable_packet
#print axioms External.Chord.PacketTest.image_deficit
#print axioms External.Chord.PacketTest.no_stable_image
#print axioms External.Chord.PacketTest.deviation_bound
#print axioms External.Chord.PacketTest.stable_inside
#print axioms External.Chord.PacketTest.intersection_bound
#print axioms External.Chord.PacketTest.trapped_le
#print axioms External.Chord.PacketTest.trapped_count
#print axioms External.Chord.PacketTest.trapped_zero
#print axioms External.Chord.PacketTest.escape_image
#print axioms External.Chord.PacketTest.deviations_le
#print axioms External.Chord.PacketTest.quadratic_bound
#print axioms External.Chord.PacketTest.quadratic_multiplicity
#print axioms External.Chord.PacketTest.quadratic_weight
#print axioms External.Chord.PacketTest.detect_quadratics
#print axioms External.Chord.PacketTest.centered_mem
#print axioms External.Chord.PacketTest.error_centered
#print axioms External.Chord.PacketTest.shift_centered
#print axioms External.Chord.PacketTest.quotient_dimension
#print axioms External.Chord.PacketTest.centered_weight
#print axioms External.Chord.PacketTest.centered_stable
#print axioms External.Chord.PacketTest.centered_bound
#print axioms External.Chord.PacketTest.lift_inside
#print axioms External.Chord.PacketTest.centered_multiplicity
#print axioms External.Chord.PacketTest.first_multiplicity
#print axioms External.Chord.PacketTest.rowFixed_mem
#print axioms External.Chord.PacketTest.cover_injection
#print axioms External.Chord.PacketTest.cover_rank
#print axioms External.Chord.PacketTest.packet_cover_rank
#print axioms External.Chord.PacketTest.shift_add
#print axioms External.Chord.PacketTest.mass_of_rows
#print axioms External.Chord.PacketTest.motion_tests
#print axioms External.Chord.PacketTest.packet_mass
#print axioms External.Chord.PacketTest.detect_mass
#print axioms External.Chord.PacketTest.detect_cover
#print axioms External.Chord.PacketTest.detect_centered
#print axioms External.Chord.PacketTest.certificates_of_motion_failure
#print axioms PathGeometry.motion_word_tests_iff
#print axioms PathGeometry.motion_boundary_iff
#print axioms Palcoux.theorem11_of_motion_tests
#print axioms External.Chord.PacketTest.centered_row
#print axioms External.Chord.PacketTest.centered_twice
#print axioms External.Chord.PacketTest.centered_global
#print axioms External.Chord.PacketTest.deleted_iff
#print axioms External.Chord.PacketTest.centered_deleted
#print axioms External.Chord.PacketTest.error_image
#print axioms External.Chord.PacketTest.error_kernel
#print axioms External.Chord.PacketTest.shift_image
#print axioms External.Chord.PacketTest.dimension_map
#print axioms External.Chord.PacketTest.reference_loss
#print axioms External.Chord.PacketTest.admissible_iff
#print axioms External.Chord.PacketTest.single_admissible
#print axioms External.Chord.PacketTest.admissible_empty
#print axioms External.Chord.PacketTest.add_row_kernel
#print axioms External.Chord.PacketTest.admissible_step
#print axioms External.Chord.PacketTest.compatible_dimension
#print axioms External.Chord.PacketTest.count_all_shifts
#print axioms External.Chord.PacketTest.fixed_loss
#print axioms External.Chord.PacketTest.row_rank_shift
#print axioms External.Chord.PacketTest.common_image_sum
#print axioms External.Chord.PacketTest.sum_motion_ranks
#print axioms External.Chord.PacketTest.combined_bound
#print axioms External.Chord.PacketTest.projected_iff
#print axioms External.Chord.PacketTest.shared_iff
#print axioms External.Chord.PacketTest.projected_dimension
#print axioms External.Chord.PacketTest.centered_error_shift
#print axioms External.Chord.PacketTest.centered_sum
#print axioms External.Chord.PacketTest.relative_rank
#print axioms External.Chord.PacketTest.centered_total_le
#print axioms External.Chord.PacketTest.centered_total
#print axioms External.Chord.PacketTest.centered_count
#print axioms External.Chord.PacketTest.adjusted_bound
#print axioms External.Chord.PacketTest.deleted_le_common
#print axioms External.Chord.PacketTest.shared_le_common
#print axioms External.Chord.PacketTest.projected_le_pairs
#print axioms External.Chord.PacketTest.pair_bound
#print axioms External.Chord.PacketTest.portable_iff
#print axioms External.Chord.PacketTest.shift_portable
#print axioms External.Chord.PacketTest.transport_portable
#print axioms External.Chord.PacketTest.portable_le_centered
#print axioms External.Chord.PacketTest.paired_iff
#print axioms External.Chord.PacketTest.paired_kernel
#print axioms External.Chord.PacketTest.paired_image
#print axioms External.Chord.PacketTest.paired_singleton
#print axioms External.Chord.PacketTest.single_rank
#print axioms External.Chord.PacketTest.paired_ranks
#print axioms External.Chord.PacketTest.freedom_eq
#print axioms External.Chord.PacketTest.paired_full
#print axioms External.Chord.PacketTest.freedom_independent
#print axioms External.Chord.PacketTest.error_portable
#print axioms External.Chord.PacketTest.freedom_bound
#print axioms External.Chord.PacketTest.weighted_loss
#print axioms External.Chord.PacketTest.paired_le_preimage
#print axioms External.Chord.PacketTest.paired_dimension
#print axioms External.Chord.PacketTest.paired_upper
#print axioms External.Chord.PacketTest.paired_rank_shift
#print axioms External.Chord.PacketTest.centered_deleted_portable
#print axioms External.Chord.PacketTest.loss_le_freedom
#print axioms External.Chord.PacketTest.paired_combined
#print axioms External.Chord.PacketTest.paired_adjusted
#print axioms External.Chord.PacketTest.paired_bounds
#print axioms External.Chord.PacketTest.first_bounds
#print axioms External.Chord.PacketTest.simultaneous_tests
#print axioms External.Chord.PacketTest.simultaneous_one
#print axioms External.Chord.PacketTest.detect_simultaneous
#print axioms External.Chord.PacketTest.detect_supported
#print axioms External.Chord.PacketTest.detect_pairs
#print axioms PathGeometry.simultaneous_word_tests_iff
#print axioms PathGeometry.simultaneous_boundary_iff
#print axioms Palcoux.theorem11_of_simultaneous_tests
#print axioms External.Chord.PacketTest.step_power
#print axioms External.Chord.PacketTest.step_inverse
#print axioms External.Chord.PacketTest.endpoint_recut
#print axioms External.Chord.PacketTest.twist_recut
#print axioms External.Chord.PacketTest.recut_action
#print axioms External.Chord.PacketTest.recut_rep
#print axioms External.Chord.PacketTest.recut_intertwines
#print axioms External.Chord.PacketTest.recut_multiplicity
#print axioms External.Chord.PacketTest.word_intertwines
#print axioms External.Chord.PacketTest.word_injective
#print axioms External.Chord.PacketTest.word_multiplicity
#print axioms External.Chord.PacketTest.target_rank
#print axioms External.Chord.PacketTest.deleted_rank
#print axioms External.Chord.PacketTest.interval_proper
#print axioms External.Chord.PacketTest.interval_range
#print axioms External.Chord.PacketTest.interval_map
#print axioms External.Chord.PacketTest.endpoints_valid
#print axioms External.Chord.PacketTest.endpoints_cons
#print axioms External.Chord.PacketTest.endpoints_commute
#print axioms External.Chord.PacketTest.endpoints_left
#print axioms External.Chord.PacketTest.endpoint_right
#print axioms External.Chord.PacketTest.endpoints_factor
#print axioms External.Chord.PacketTest.chain_mem
#print axioms External.Chord.PacketTest.active_after
#print axioms External.Chord.PacketTest.chain_rank
#print axioms External.Chord.PacketTest.recut_chain_rank
#print axioms External.Chord.PacketTest.chain_tests
#print axioms External.Chord.PacketTest.detect_chain_failure
#print axioms External.Chord.PacketTest.detect_chain
#print axioms External.Chord.PacketTest.repeated_right
#print axioms External.Chord.PacketTest.repeated_le_overlap
#print axioms External.Chord.PacketTest.replicate_sorted
#print axioms External.Chord.PacketTest.overlap_rank
#print axioms External.Chord.PacketTest.detect_power
#print axioms External.Chord.PacketTest.detect_middle
#print axioms External.Chord.PacketTest.FourReflections.equal_off_axis
#print axioms External.Chord.PacketTest.FourReflections.common_constant
#print axioms External.Chord.PacketTest.FourReflections.separated_lines
#print axioms External.Chord.PacketTest.FourReflections.detect_triple
#print axioms External.Chord.PacketTest.FourReflections.detect_reflections
#print axioms External.Chord.PacketTest.split_image_sum
#print axioms External.Chord.PacketTest.partial_intersection_bound
#print axioms External.Chord.PacketTest.intersection_le_row
#print axioms External.Chord.PacketTest.interval_common
#print axioms External.Chord.PacketTest.commonOn_eq
#print axioms External.Chord.PacketTest.middle_stable
#print axioms External.Chord.PacketTest.escape_near_end
#print axioms External.Chord.PacketTest.minimal_excess
#print axioms External.Chord.PacketTest.minimal_line
#print axioms External.Chord.PacketTest.detect_end_invariance
#print axioms External.Chord.PacketTest.detect_minimal_ends
#print axioms External.Chord.PacketTest.detect_end_quadratics
#print axioms PathGeometry.chain_word_tests_iff
#print axioms PathGeometry.chain_boundary_iff
#print axioms Palcoux.theorem11_of_chain_tests
#print axioms External.Chord.PacketTest.Extremal.core_mem
#print axioms External.Chord.PacketTest.Extremal.left_count
#print axioms External.Chord.PacketTest.Extremal.right_count
#print axioms External.Chord.PacketTest.Extremal.outside_count
#print axioms External.Chord.PacketTest.Extremal.core_count
#print axioms External.Chord.PacketTest.Extremal.left_lt
#print axioms External.Chord.PacketTest.Extremal.lt_right
#print axioms External.Chord.PacketTest.Extremal.ends_separate
#print axioms External.Chord.PacketTest.Extremal.Thin.sup_dim
#print axioms External.Chord.PacketTest.Extremal.Thin.rigid
#print axioms External.Chord.PacketTest.Extremal.Steps.flip
#print axioms External.Chord.PacketTest.Extremal.Steps.keeps
#print axioms External.Chord.PacketTest.Extremal.Steps.dimMap
#print axioms External.Chord.PacketTest.Extremal.Steps.same
#print axioms External.Chord.PacketTest.Extremal.Steps.keeps_iff
#print axioms External.Chord.PacketTest.Extremal.Thin.plane
#print axioms External.Chord.PacketTest.Extremal.plane_before
#print axioms External.Chord.PacketTest.Extremal.equal_planes
#print axioms External.Chord.PacketTest.Extremal.preserve_plane
#print axioms External.Chord.PacketTest.Extremal.span_stable
#print axioms External.Chord.PacketTest.Extremal.Sharp.tight
#print axioms External.Chord.PacketTest.Extremal.Sharp.earlier
#print axioms External.Chord.PacketTest.Extremal.Sharp.later
#print axioms External.Chord.PacketTest.Extremal.Sharp.middle
#print axioms External.Chord.PacketTest.Extremal.recut_at
#print axioms External.Chord.PacketTest.Extremal.recut_between
#print axioms External.Chord.PacketTest.Extremal.recut_back
#print axioms External.Chord.PacketTest.Extremal.Sharp.ends
#print axioms External.Chord.PacketTest.Extremal.Sharp.other
#print axioms External.Chord.PacketTest.Extremal.Coherent.left_plane
#print axioms External.Chord.PacketTest.Extremal.Coherent.right_plane
#print axioms External.Chord.PacketTest.Extremal.projected_steps
#print axioms External.Chord.PacketTest.Extremal.projected_sharp
#print axioms External.Chord.PacketTest.Extremal.projected_coherent
#print axioms External.Chord.PacketTest.Extremal.Coherent.plane_stability
#print axioms External.Chord.PacketTest.Extremal.Coherent.invariant
#print axioms External.Chord.PacketTest.Extremal.target_minimum
#print axioms External.Chord.PacketTest.Extremal.minimum_onto
#print axioms External.Chord.PacketTest.Extremal.no_small_invariant
#print axioms External.Chord.PacketTest.Extremal.strict_minimum
#print axioms External.Chord.PacketTest.large_first
#print axioms External.Chord.PacketTest.detect_minimum
#print axioms PathGeometry.minimum_word_tests_iff
#print axioms PathGeometry.minimum_boundary_iff
#print axioms Palcoux.theorem11_of_minimum_tests
#print axioms External.Chord.PacketTest.FourReflections.motion_eval
#print axioms External.Chord.PacketTest.FourReflections.motion_sum
#print axioms External.Chord.PacketTest.FourReflections.motion_diag
#print axioms External.Chord.PacketTest.FourReflections.motion_square
#print axioms External.Chord.PacketTest.FourReflections.motion_cube
#print axioms External.Chord.PacketTest.FourReflections.change_signs
#print axioms External.Chord.PacketTest.FourReflections.off_diagonal
#print axioms External.Chord.PacketTest.FourReflections.isolate
#print axioms External.Chord.PacketTest.FourReflections.irreducible
#print axioms External.Chord.PacketTest.FourReflections.constant_ne
#print axioms External.Chord.PacketTest.FourReflections.deletion
#print axioms External.Chord.PacketTest.FourReflections.equal_motion
#print axioms External.Chord.PacketTest.FourReflections.no_common
#print axioms External.Chord.PacketTest.FourReflections.full_span
#print axioms External.Chord.PacketTest.FourReflections.sharpness
#print axioms Palcoux.theorem11_full_of_references
#print axioms Palcoux.theorem11_standard_of_references
#print axioms Linking.canonical
#print axioms ModuleLink.gradedCorner
#print axioms ModuleLink.equation9_5
#print axioms Palcoux.theorem12_of_references
#print axioms Palcoux.corollary13_basedRing_of_references
#print axioms Palcoux.corollary13_quasiHopf_of_references
#print axioms Palcoux.kaplanskySixth_of_references
#print axioms Local.theorem1_4_of_references
#print axioms Local.equation1_2_of_references
#print axioms Palcoux.corollary92
#print axioms Palcoux.corollary102_of_references
#print axioms Palcoux.theorem14_pseudoUnitary_of_references
#print axioms Palcoux.integer_quotient_of_references
#print axioms External.CollisionTree.commute
#print axioms External.CollisionTree.product
#print axioms External.disk_collision
#print axioms External.CollisionCharts.lift
#print axioms External.CollisionCharts.peripheral
#print axioms External.OnConfigurationCovers
#print axioms External.OnConfigurationCovers.colored
#print axioms FusionCategory.intrinsicDim_eq
#print axioms squaredNorm_eq_of_scalar
#print axioms Palcoux.positiveNorm_spec
#print axioms Palcoux.Intrinsic
#print axioms Palcoux.intrinsic_iff
#print axioms Tower.global_eq
#print axioms global_div_norm_of_quadratic_stage
#print axioms divisibility_of_common_noninvertible_norm
#print axioms Tower.two_label_quotient
#print axioms Tower.obstruction_of_failure
#print axioms divisibility_of_terminal_tests
#print axioms generator_test_iff
#print axioms Tower.induction_moments
#print axioms Tower.spectrum_lower
#print axioms Tower.of_central_row
#print axioms Tower.gram_bound
#print axioms divisibility_of_mixed_test
#print axioms divisibility_of_small_spectra
#print axioms center_generator_test_iff
#print axioms DeligneExchange.tensorAction
#print axioms DeligneExchange.norm_induction
#print axioms DeligneExchange.realize_square
#print axioms selfDual_spherical_test_iff
#print axioms Tower.four_twist_order
#print axioms Tower.four_test_of_failure
#print axioms Tower.half_global_of_selfDual
#print axioms Tower.FourTest.product
#print axioms Tower.third_moment_zero
#print axioms Tower.fourth_roots_of_no_cubic
#print axioms Tower.of_four_twists
#print axioms Tower.local_character_field
#print axioms Tower.integral_of_local_quadratic
#print axioms IsTensorGenerator.global_mem_of_square
#print axioms Tower.weak_of_second_line
#print axioms Tower.integral_four_of_no_cubic
#print axioms Tower.Perron.pair_character
#print axioms Tower.Perron.pair_index_of_failure
#print axioms Tower.Perron.mixing_bounds
#print axioms Tower.Perron.pair_lagrange
#print axioms Tower.Perron.pair_stage_gap
#print axioms Tower.Perron.integral_pair_stage_bound
#print axioms Tower.pair_six_of_small_stage
#print axioms Tower.Perron.pair_stage_bound
#print axioms Tower.pair_twist_alternatives
#print axioms Tower.of_pair_indices
#print axioms Tower.pair_large_spectrum
#print axioms Tower.Perron.of_prime_pair
#print axioms Tower.Perron.equal_of_squarefree_gcd
#print axioms Tower.Perron.first_pair_cutoff
#print axioms Tower.Perron.pair_indicator_test
#print axioms Tower.Perron.of_small_first_pair
#print axioms Tower.second_character_int
#print axioms Tower.second_exchange
#print axioms Tower.indicator_divisor
#print axioms Tower.Perron.pair_second_exchange
#print axioms Tower.Perron.index_square
#print axioms Tower.Perron.link_row
#print axioms Tower.Perron.link_indicator
#print axioms Tower.Perron.exclude490
#print axioms Tower.Perron.index_four_34
#print axioms Tower.Perron.of_first_pair_below_650
#print axioms Tower.square_channel
#print axioms Tower.channel_twist_move
#print axioms Tower.loop_twist_field
#print axioms Tower.prime_rotation
#print axioms Tower.prime_channel
#print axioms Tower.local_prime_transport
#print axioms Tower.PowerRelation.square
#print axioms Tower.PowerRelation.forces_order
#print axioms Tower.PowerRelation.forces_dimension
#print axioms Tower.channels_of_failure
#print axioms Tower.of_power_gram
#print axioms MinimalObstruction.power_escape
#print axioms Tower.of_nonintegral_four
#print axioms DeligneExchange.marked_lift
#print axioms degree_two_generator_test_iff
#print axioms Tower.spectrum_translate
#print axioms Tower.even_spectrum_of_degree
#print axioms Tower.disjoint_terminal
#print axioms divisibility_of_orbit_excess
#print axioms divisibility_of_graded_rank
#print axioms Tower.CenterObstruction.paired
#print axioms Tower.CenterObstruction.odd_four
#print axioms selfDual_generator_test_iff
#print axioms divisibility_of_stable_orbits
#print axioms boundedDiagonal_of_nilpotent
#print axioms LocalChain.local_divisibility_of_nilpotent_side
#print axioms divisibility_of_nilpotent_sides
#print axioms Tower.Obstruction.failure_complex
#print axioms Tower.Obstruction.excluded
#print axioms divisibility_of_rank_three
#print axioms Tower.Perron.partial_mass
#print axioms Tower.Perron.of_partial_dimension
#print axioms Tower.Perron.rankThreeArithmetic
#print axioms Tower.Perron.rankThreeConjugate
#print axioms divisibility_of_stage_le_three
#print axioms Tower.terminal_excess
#print axioms Tower.Perron.pair_crossing
#print axioms Tower.Perron.pair_dimension
#print axioms Tower.Perron.pair_rankThree_generators
#print axioms Tower.graded_mass
#print axioms Tower.pair_graded_quotient
#print axioms Tower.pair_even_generators
#print axioms Tower.pair_integral_bound
#print axioms Tower.even_pair_obstruction
#print axioms Tower.Residue.separate
#print axioms Tower.Residue.of_failure
#print axioms Tower.PrimeOrbit.common_prime
#print axioms Tower.JointObstruction.pair
#print axioms Tower.joint_of_failure
#print axioms divisibility_of_prime_support
#print axioms Tower.PrimeOrbit.Test.minor
#print axioms Tower.of_coprime_minors
#print axioms Tower.PrimeOrbit.shared
#print axioms Tower.PrimeOrbit.Test.eigenvector
#print axioms Tower.PrimeOrbit.Test.matching
#print axioms Tower.PrimeOrbit.Test.shifted
#print axioms Tower.of_coprime_certificates
#print axioms Tower.local_class
#print axioms Tower.PrimeOrbit.Test.local_output
#print axioms Tower.of_local_minors
#print axioms Tower.of_local_products
#print axioms Tower.Residue.cancel_square
#print axioms Tower.Residue.compression
#print axioms Tower.JointObstruction.edge
#print axioms Tower.JointObstruction.diagonal
#print axioms Tower.of_pair_zero_diagonal
#print axioms Tower.of_local_edge_covers
#print axioms Tower.JointObstruction.between
#print axioms Tower.JointObstruction.graded
#print axioms Tower.OrbitProjector.orbit_trace
#print axioms Tower.OrbitProjector.signed_trace
#print axioms Tower.FiniteCharacter.generates
#print axioms Tower.JointObstruction.orbit_generated
#print axioms Tower.of_projected_trace
#print axioms Tower.bad_generates
#print axioms Tower.intrinsic_orbit_generation
#print axioms Tower.of_orbit_generation_gap
#print axioms Tower.pair_loops_generate
#print axioms Tower.of_pair_loop_gap
#print axioms divisibility_of_stage_survivors
#print axioms Tower.orbit_product
#print axioms Tower.norm_factor
#print axioms Tower.stage_index
#print axioms Tower.pair_index_quotient
#print axioms Tower.Residue.product_survives
#print axioms Tower.SignedElimination.minor
#print axioms Tower.SignedElimination.common_prime
#print axioms Tower.SignedElimination.of_coprime
#print axioms Tower.SignedElimination.of_certificates
#print axioms Tower.SignedElimination.PrimeTest.mixed
#print axioms Tower.PairBlock.of_signed_content
#print axioms Tower.PairBlock.of_content
#print axioms Tower.Cross.compressed_integral
#print axioms Tower.Cross.evaluate_compress
#print axioms Tower.SignedElimination.of_columns
#print axioms Tower.SignedElimination.of_mixed_content
#print axioms Tower.SignedElimination.of_mixed_cuts
#print axioms Tower.SignedElimination.of_unit_cuts
#print axioms Tower.CrossObstruction.content
#print axioms Tower.translate_escape
#print axioms Tower.CrossObstruction.deep_mixing
#print axioms Tower.deep_multiplicity
#print axioms Tower.Perron.ambient_equation
#print axioms Tower.Perron.ambient_bound
#print axioms Tower.Perron.deep_large
#print axioms Tower.overlap_mass
#print axioms Tower.of_overlap_norm
#print axioms Tower.of_isolated_overlap
#print axioms Tower.SignedElimination.PrimeTest.cross_cover
#print axioms Tower.CrossObstruction.meets
#print axioms Tower.second_piece
#print axioms Tower.of_second_pair
#print axioms Tower.pair_cube_escape
#print axioms Tower.of_pair_noncommuting
#print axioms Tower.Residue.ideal_transfer
#print axioms Tower.Residue.indicator_protection
#print axioms Tower.Residue.indicator_joint
#print axioms Tower.IndicatorTest.self_dual
#print axioms Tower.of_indicator_tests
#print axioms Tower.spectrum_frobenius
#print axioms Tower.winding_sum
#print axioms Tower.winding_difference
#print axioms Tower.winding_divisor
#print axioms Tower.winding_frobenius
#print axioms Tower.power_entry_outside
#print axioms Tower.power_entry_divisor
#print axioms Tower.Residue.row_protection
#print axioms Tower.Residue.row_joint
#print axioms Tower.RowDivisorTest.outside
#print axioms Tower.RowDivisorTest.power
#print axioms Tower.RowDivisorTest.two_twists
#print axioms Tower.inductionEntry_powerColumn
#print axioms Tower.RowDivisorTest.gram
#print axioms Tower.RowDivisorTest.gram_twists
#print axioms Tower.of_gram_twists
#print axioms Tower.winding_frobenius_phase
#print axioms Tower.scaled_phase_pair
#print axioms Tower.power_entry_phase
#print axioms Tower.paired_power_divisor
#print axioms Tower.sign_of_pair_congruences
#print axioms Tower.RowDivisorTest.paired
#print axioms Tower.RowDivisorTest.common_sign
#print axioms Tower.phase_exponent
#print axioms Tower.RowDivisorTest.iterated_sign
#print axioms Tower.RowDivisorTest.gram_period
#print axioms Tower.RowDivisorTest.even_return
#print axioms Tower.of_gram_period
#print axioms Tower.RelationDivisorTest.rows
#print axioms Tower.Residue.relation_protection
#print axioms Tower.Residue.relation_joint
#print axioms Tower.virtual_moments
#print axioms Tower.TwistMoments.four_divisor
#print axioms Tower.RelationDivisorTest.twist_transfer
#print axioms Tower.RelationDivisorTest.four
#print axioms Tower.RelationDivisorTest.missing_four
#print axioms Tower.RelationDivisorTest.four_order
#print axioms Tower.witness_subset
#print axioms Tower.witness_neg
#print axioms Tower.RelationDivisorTest.exhausts_four
#print axioms DeligneExchange.tau_factor
#print axioms DeligneExchange.tau_nonintegral
#print axioms DeligneExchange.fibonacci_extension
#print axioms DeligneExchange.of_marked_norm
#print axioms DeligneExchange.sixteen_mul_selfDual_norm
#print axioms DeligneExchange.eighty_mul
#print axioms nonNaturalNormTest_iff
#print axioms Tower.Perron.irrational_mass
#print axioms Tower.Perron.irrational_actor
#print axioms nonweak_of_norm
#print axioms DyadicMotion.cubic
#print axioms DeligneExchange.cubic_factor
#print axioms DeligneExchange.cubic_extension
#print axioms divisibility_of_selfDualMultiple
#print axioms moving_multiple
#print axioms movingNormTest_iff
#print axioms Tower.moving_actor
#print axioms Tower.three_ratios
#print axioms Tower.orbit_triples
#print axioms Tower.triple_rank
#print axioms Tower.PrimeOrbit.actor_span
#print axioms Tower.PrimeOrbit.actor_period
#print axioms Tower.PrimeOrbit.Test.field_rank
#print axioms Tower.PrimeOrbit.actor_degree_dvd
#print axioms Tower.PrimeOrbit.actor_square_mem
#print axioms Tower.PrimeOrbit.actor_tower
#print axioms Tower.PrimeOrbit.Test.degree_sequence
#print axioms Tower.PrimeOrbit.of_certificate_rank
#print axioms Tower.PrimeOrbit.of_stage_ranks
#print axioms Tower.Residue.project_pair
#print axioms Tower.Residue.project_kills
#print axioms Tower.Residue.projected_residue
#print axioms Tower.Residue.projected_joint
#print axioms Tower.PrimeOrbit.ProjectedIdeal.column
#print axioms Tower.PrimeOrbit.Test.projected_zero
#print axioms Tower.PrimeOrbit.Test.projected_degrees
#print axioms Tower.PrimeOrbit.Test.projected_minor
#print axioms Tower.PrimeOrbit.of_coprime_actors
#print axioms Tower.PrimeOrbit.of_projected_degrees
#print axioms Tower.PrimeOrbit.Test.actor_support
#print axioms Tower.PrimeOrbit.ActorSupport.loop
#print axioms Tower.PrimeOrbit.of_isolated_loops
#print axioms Tower.PrimeOrbit.separated_columns
#print axioms Tower.PrimeOrbit.nonzero_minor
#print axioms Tower.PrimeOrbit.Triple.nonzero_columns
#print axioms Tower.PrimeOrbit.of_column_divisors
#print axioms Tower.PrimeOrbit.Test.triple_period
#print axioms Tower.PrimeOrbit.allowedSeven_of_cubic
#print axioms Tower.PrimeOrbit.cubicPair_of_subcategory
#print axioms Tower.PrimeOrbit.of_cubic_minor
#print axioms Tower.PrimeOrbit.Test.triples
#print axioms Tower.PrimeOrbit.Triple.mixing_moves
#print axioms Tower.PrimeOrbit.Triple.cyclic_ne
#print axioms Tower.PrimeOrbit.Triple.cyclic_dvd
#print axioms Tower.PrimeOrbit.of_binary_triple
#print axioms Tower.PrimeOrbit.row_norm_lt
#print axioms Tower.PrimeOrbit.five_lt_of_repeated
#print axioms Tower.PrimeOrbit.Triple.perron_conjugate
#print axioms Tower.PrimeOrbit.Triple.first_conjugate
#print axioms Tower.PrimeOrbit.Triple.of_partial_dimension
#print axioms Tower.PrimeOrbit.Triple.mixes_iff
#print axioms Tower.PrimeOrbit.Test.actions
#print axioms Tower.PrimeOrbit.of_small_triple
#print axioms Tower.PrimeOrbit.Test.no_cubic
#print axioms Tower.PrimeOrbit.of_cubic_triple
#print axioms Tower.rank_seven
#print axioms DeligneExchange.of_marked_subcategory
#print axioms DeligneExchange.Persistent.cover
#print axioms DeligneExchange.Persistent.restrict
#print axioms DeligneExchange.Persistent.stage
#print axioms DeligneExchange.fibonacci_path
#print axioms DeligneExchange.sixteen_mul_persistent
#print axioms DeligneExchange.persistent_multiple
#print axioms DeligneExchange.divisibility_of_fibonacci
#print axioms Tower.six_of_two_actors
#print axioms Tower.six_in_span
#print axioms Tower.six_rank
#print axioms Tower.rank_twelve
#print axioms Tower.PrimeOrbit.span_le_action
#print axioms Tower.PrimeOrbit.full_span_minor
#print axioms DeligneExchange.ReachesLoop.cover
#print axioms DeligneExchange.ReachesLoop.restrict
#print axioms DeligneExchange.FibonacciLoop.stage
#print axioms DeligneExchange.FibonacciLoop.matrix
#print axioms DeligneExchange.FibonacciLoop.involutive
#print axioms DeligneExchange.FibonacciLoop.support
#print axioms DeligneExchange.FibonacciLoop.closed_support
#print axioms DeligneExchange.FibonacciLoop.even_orbit
#print axioms DeligneExchange.FibonacciLoop.even_support
#print axioms DeligneExchange.two_or_four
#print axioms DeligneExchange.paired_test
#print axioms DeligneExchange.of_paired_minors
#print axioms DeligneExchange.FibonacciLoop.pair_dvd
#print axioms DeligneExchange.FibonacciLoop.vanish_small
#print axioms DeligneExchange.FibonacciLoop.mate_row
#print axioms DeligneExchange.FibonacciLoop.repeated_of_distinct
#print axioms DeligneExchange.FibonacciLoop.repeated
#print axioms DeligneExchange.FibonacciLoop.of_distinct_columns
#print axioms DeligneExchange.FibonacciLoop.of_six
#print axioms Tower.OrbitDegree.orbit_eq
#print axioms Tower.OrbitDegree.stage_eq
#print axioms Tower.OrbitDegree.suborbit_eq
#print axioms Tower.OrbitDegree.ratio_of_unit
#print axioms Tower.OrbitDegree.ThreeTable.cubic_unit
#print axioms Tower.OrbitDegree.three_safe
#print axioms Tower.OrbitDegree.of_small_generators
#print axioms Tower.OrbitDegree.bounds
#print axioms Tower.OrbitDegree.preserves_iff
#print axioms Tower.OrbitDegree.saturated
#print axioms Tower.OrbitDegree.everywhere
#print axioms Tower.OrbitDegree.six_both
#print axioms Tower.OrbitDegree.of_cubic_orbit
#print axioms Tower.OrbitDegree.degree_two
#print axioms Tower.OrbitDegree.of_small_cross
#print axioms Tower.OrbitDegree.field_degree
#print axioms Tower.OrbitDegree.prime_two
#print axioms Tower.OrbitDegree.fixed_square
#print axioms Tower.OrbitDegree.stationary_iff
#print axioms Tower.OrbitDegree.of_stationary_cross
#print axioms Tower.OrbitDegree.restrictions
#print axioms Tower.OrbitDegree.Golden.thin_minor
#print axioms Tower.OrbitDegree.Golden.nonzero
#print axioms Tower.OrbitDegree.Golden.annihilate
#print axioms Tower.OrbitDegree.block_formula
#print axioms Tower.OrbitDegree.symmetric_block
#print axioms Tower.OrbitDegree.Frame.det_ne
#print axioms Tower.OrbitDegree.Frame.prime_dvd
#print axioms Tower.OrbitDegree.Frame.repeat_of_prime
#print axioms Tower.OrbitDegree.Frame.clear_of_small
#print axioms Tower.OrbitDegree.actor_minors
#print axioms Tower.OrbitDegree.of_binary_six
#print axioms Tower.OrbitDegree.of_small_six
#print axioms Tower.OrbitDegree.joint_bound
#print axioms Tower.OrbitDegree.conjugate_rows
#print axioms Tower.OrbitDegree.character_bound
#print axioms Tower.OrbitDegree.positive_of_full
#print axioms Tower.OrbitDegree.lift_stage
#print axioms Tower.OrbitDegree.dichotomy
#print axioms Tower.OrbitDegree.GlobalConjugacy.iff_fp
#print axioms Tower.OrbitDegree.iff_fp_of_short
#print axioms Tower.OrbitDegree.summed_degree
#print axioms CatLib.InducedUnit.exists_galois_unit_of_fixed_fp
#print axioms CatLib.InducedUnit.galois_ratio_on_channel_of_fixed_fp
#print axioms Tower.OrbitDegree.fixed_channels
#print axioms Tower.OrbitDegree.global_in_fp
#print axioms Tower.OrbitDegree.adjoint_field
#print axioms Tower.OrbitDegree.adjoint_degree_dvd
#print axioms Tower.OrbitDegree.iff_fp_of_below_double
#print axioms Tower.OrbitDegree.twelve_on_orbit
#print axioms Tower.OrbitDegree.twenty_four
#print axioms Tower.OrbitDegree.fp_excluded
#print axioms Tower.OrbitDegree.perron_obstruction
#print axioms Tower.OrbitDegree.subcategory_fp
#print axioms Tower.OrbitDegree.global_in_dimField
#print axioms Tower.OrbitDegree.field_eq_global
#print axioms Tower.OrbitDegree.orbit_degree_global
#print axioms Tower.OrbitDegree.global_of_short_stage
#print axioms Tower.OrbitDegree.global_of_short_rank
#print axioms Tower.Residue.scalar_kernel
#print axioms CatLib.scaled_factors_of_coeff_dvd
#print axioms Tower.OrbitDegree.orthogonal
#print axioms Tower.OrbitDegree.projector
#print axioms Tower.OrbitDegree.reads_full
#print axioms Tower.OrbitDegree.resolution
#print axioms Tower.OrbitDegree.Reads.decompose
#print axioms Tower.OrbitDegree.full_of_dNumber
#print axioms Tower.OrbitDegree.of_conjugates
#print axioms Tower.OrbitDegree.escape_full
#print axioms Tower.OrbitDegree.escape_missing
#print axioms Tower.OrbitDegree.Reads.prime_of_dNumber
#print axioms Tower.OrbitDegree.norm_square
#print axioms Tower.OrbitDegree.of_normRatio
#print axioms Tower.OrbitDegree.square_of_polynomial
#print axioms Tower.OrbitDegree.of_polynomial
#print axioms Tower.OrbitDegree.prime_denominator
#print axioms Tower.OrbitDegree.arithmetic_test
#print axioms Tower.OrbitDegree.entry_projector
#print axioms Tower.OrbitDegree.entry_one
#print axioms Tower.OrbitDegree.entry_divide
#print axioms Tower.OrbitDegree.entry_escapes
#print axioms Tower.OrbitDegree.entry_prime
#print axioms Tower.OrbitDegree.entry_polynomial
#print axioms Tower.OrbitDegree.entry_denominator
#print axioms Tower.OrbitDegree.row_content
#print axioms Tower.OrbitDegree.failure_of_dNumber
#print axioms Tower.OrbitDegree.of_primitive_dNumber
#print axioms Tower.OrbitDegree.weight_content
#print axioms Tower.OrbitDegree.of_content_index
#print axioms Tower.OrbitDegree.excess_of_dNumber
#print axioms Tower.OrbitDegree.entry_test
#print axioms Tower.OrbitDegree.polynomial_multiplier
#print axioms Tower.OrbitDegree.of_polynomial_index
#print axioms Tower.OrbitDegree.polynomial_excess
#print axioms Tower.OrbitDegree.visible_span
#print axioms Tower.OrbitDegree.visible_card
#print axioms Tower.OrbitDegree.visible_pair
#print axioms Tower.OrbitDegree.surviving_span
#print axioms Tower.OrbitDegree.span_test
#print axioms Tower.OrbitDegree.row_ideal
#print axioms Tower.OrbitDegree.scaled_pair
#print axioms Tower.OrbitDegree.denominator_ideal
#print axioms Tower.OrbitDegree.Clears.transport
#print axioms Tower.OrbitDegree.Clears.cross
#print axioms Tower.OrbitDegree.orbit_factorization
#print axioms Tower.OrbitDegree.norm_family
#print axioms Tower.OrbitDegree.Clears.square
#print axioms Tower.OrbitDegree.of_ideal_square
#print axioms Tower.OrbitDegree.of_global_ideal_square
#print axioms Tower.OrbitDegree.of_squarefree_ideal
#print axioms Tower.OrbitDegree.of_absorbed_norm
#print axioms Tower.OrbitDegree.of_squarefree_norm
#print axioms Tower.OrbitDegree.common_prime
#print axioms Tower.OrbitDegree.joint_defect
#print axioms Tower.OrbitDegree.common_square
#print axioms Tower.OrbitDegree.prime_square_norm
#print axioms Tower.OrbitDegree.Clears.factor
#print axioms Tower.OrbitDegree.coefficientSum_eq
#print axioms Tower.OrbitDegree.block_test
#print axioms Tower.OrbitDegree.block_norm
#print axioms Tower.OrbitDegree.intrinsic_scalar
#print axioms Tower.OrbitDegree.ideal_test
#print axioms Tower.OrbitDegree.failure_ideals
#print axioms Tower.OrbitDegree.blockSize_dvd
#print axioms Tower.OrbitDegree.failure_blockSize
#print axioms Tower.OrbitDegree.of_squarefree_block_gcd
#print axioms Tower.OrbitDegree.golden_norm
#print axioms Tower.OrbitDegree.noGoldenRoot_two
#print axioms Tower.OrbitDegree.noGoldenRoot_three
#print axioms Tower.OrbitDegree.golden_test
#print axioms Tower.OrbitDegree.failure_golden
#print axioms Tower.OrbitDegree.of_golden_block
#print axioms Tower.OrbitDegree.local_fraction
#print axioms Tower.OrbitDegree.Vanishes.rational
#print axioms Tower.OrbitDegree.local_vanish
#print axioms Tower.OrbitDegree.one_place_entry
#print axioms Tower.OrbitDegree.one_place_square
#print axioms Tower.OrbitDegree.one_place_span
#print axioms Tower.OrbitDegree.full_splits
#print axioms Tower.OrbitDegree.of_single_place
#print axioms Tower.OrbitDegree.full_of_single_place
#print axioms Tower.OrbitDegree.one_place_card
#print axioms Tower.OrbitDegree.place_test
#print axioms Tower.OrbitDegree.local_vanish_at
#print axioms Tower.OrbitDegree.entry_full
#print axioms Tower.OrbitDegree.edge_trace
#print axioms Tower.OrbitDegree.edge_separation
#print axioms Tower.OrbitDegree.split_of_move
#print axioms Tower.OrbitDegree.signed_edge
#print axioms Tower.OrbitDegree.golden_conjugates
#print axioms Tower.OrbitDegree.golden_split
#print axioms Tower.OrbitDegree.relative_test
#print axioms Tower.OrbitDegree.of_no_golden_split
#print axioms Tower.OrbitDegree.local_elimination
#print axioms Tower.OrbitDegree.relative_projection
#print axioms Tower.OrbitDegree.relative_generation
#print axioms Tower.OrbitDegree.relative_span
#print axioms Tower.OrbitDegree.units_alternative
#print axioms Tower.OrbitDegree.small_forces_split
#print axioms Tower.OrbitDegree.Vanishes.fraction
#print axioms Tower.OrbitDegree.extended_norm
#print axioms Tower.OrbitDegree.Clears.relative
#print axioms Tower.OrbitDegree.relative_block
#print axioms Tower.OrbitDegree.relative_failure
#print axioms Tower.OrbitDegree.of_no_unit_split
#print axioms Tower.OrbitDegree.of_relative_block
#print axioms Tower.OrbitDegree.GlobalConjugacy.primitive
#print axioms Tower.OrbitDegree.GlobalConjugacy.vacuum_moves
#print axioms Tower.OrbitDegree.stage_vacuum
#print axioms Tower.OrbitDegree.stage_positive
#print axioms Tower.OrbitDegree.central_motion
#print axioms Tower.OrbitDegree.detects_split
#print axioms Tower.OrbitDegree.detectors_generate
#print axioms Tower.OrbitDegree.detector_degree
#print axioms Tower.OrbitDegree.detector_transitive
#print axioms Tower.OrbitDegree.of_safe_vacua
#print axioms Tower.OrbitDegree.vacuum_edge
#print axioms Tower.OrbitDegree.vacuum_branch
#print axioms Tower.OrbitDegree.of_sparse_vacua
#print axioms Tower.OrbitDegree.central_test
#print axioms Tower.OrbitDegree.small_actor_conjugate
#print axioms Tower.OrbitDegree.golden_unit
#print axioms Tower.OrbitDegree.golden_safe
#print axioms Tower.OrbitDegree.golden_of_small_moved
#print axioms Tower.OrbitDegree.fp_vacuum_gap
#print axioms Tower.OrbitDegree.Vacuum.fp_ratio
#print axioms Tower.OrbitDegree.Vacuum.golden
#print axioms Tower.OrbitDegree.small_moves_unit
#print axioms Tower.OrbitDegree.gap_over_units
#print axioms Tower.OrbitDegree.unit_field_of_small
#print axioms Tower.OrbitDegree.ratios_of_small_vacua
#print axioms Tower.OrbitDegree.of_small_vacua
#print axioms Tower.OrbitDegree.large_at_place
#print axioms Tower.OrbitDegree.VacuumActor.large
#print axioms Tower.OrbitDegree.project_scalar
#print axioms Tower.OrbitDegree.relation_pair
#print axioms Tower.OrbitDegree.relation_trace
#print axioms Tower.OrbitDegree.relation_elimination
#print axioms Tower.OrbitDegree.pivot_span
#print axioms Tower.OrbitDegree.pivot_card
#print axioms Tower.OrbitDegree.tight_dvd
#print axioms Tower.OrbitDegree.line_elimination
#print axioms Tower.OrbitDegree.remove_unit_orbit
#print axioms Tower.OrbitDegree.many_survivors
#print axioms Tower.OrbitDegree.part_vanishes
#print axioms Tower.OrbitDegree.product_killed
#print axioms Tower.OrbitDegree.tight_fusion
#print axioms Tower.OrbitDegree.isolated_fusion
#print axioms Tower.OrbitDegree.tensor_killed
#print axioms Tower.OrbitDegree.FusionPivots.pivots
#print axioms Tower.OrbitDegree.pivot_motion
#print axioms Tower.OrbitDegree.of_fusion_pivots
#print axioms Tower.OrbitDegree.vacuum_split
#print axioms Tower.OrbitDegree.pivot_test
#print axioms Tower.OrbitDegree.Separated.orth
#print axioms Tower.OrbitDegree.Separated.pick
#print axioms Tower.OrbitDegree.local_conjugates
#print axioms Tower.OrbitDegree.local_independent
#print axioms Tower.OrbitDegree.local_rank
#print axioms Tower.OrbitDegree.local_degree
#print axioms Tower.OrbitDegree.local_relative_degree
#print axioms Tower.OrbitDegree.local_ranks
#print axioms Tower.OrbitDegree.LocalRanks.mono
#print axioms Tower.OrbitDegree.of_local_ranks
#print axioms Tower.OrbitDegree.denominators_subset
#print axioms Tower.OrbitDegree.denominator_pivots
#print axioms Tower.OrbitDegree.denominators_stable
#print axioms Tower.OrbitDegree.denominator_ranks
#print axioms Tower.OrbitDegree.denominator_failure
#print axioms Tower.OrbitDegree.of_denominator_gap
#print axioms Tower.OrbitDegree.DenominatorRanks.vacuum
#print axioms Tower.OrbitDegree.Reduces.congr
#print axioms Tower.OrbitDegree.reduction_detects
#print axioms Tower.OrbitDegree.reduction_independent
#print axioms Tower.OrbitDegree.reduction_rank
#print axioms Tower.OrbitDegree.reduction_bound
#print axioms Tower.OrbitDegree.Separated.independent
#print axioms Tower.OrbitDegree.label_ratio
#print axioms Tower.OrbitDegree.label_relation
#print axioms Tower.OrbitDegree.orbit_reduction_bound
#print axioms Tower.OrbitDegree.label_missing
#print axioms Tower.OrbitDegree.normalize_row
#print axioms Tower.OrbitDegree.exact_rank_le
#print axioms Tower.OrbitDegree.exact_rank
#print axioms Tower.OrbitDegree.reduction_exact
#print axioms Tower.OrbitDegree.layer_rank
#print axioms Tower.OrbitDegree.full_layer
#print axioms Tower.OrbitDegree.layer_shift
#print axioms Tower.OrbitDegree.Separated.ordinary
#print axioms Tower.OrbitDegree.ordinary_eigen
#print axioms Tower.OrbitDegree.ordinary_relation
#print axioms Tower.OrbitDegree.missing_layer
#print axioms Tower.OrbitDegree.ratio_layer
#print axioms Tower.OrbitDegree.fusion_flag
#print axioms Tower.OrbitDegree.flag_test
#print axioms Tower.OrbitDegree.of_no_flags
#print axioms Tower.OrbitDegree.FusionFlag.act
#print axioms Tower.OrbitDegree.FusionFlag.product
#print axioms Tower.OrbitDegree.FusionFlag.boundary
#print axioms Tower.OrbitDegree.FusionFlag.compressed_rank
#print axioms Tower.OrbitDegree.FusionFlag.compressed_product
#print axioms Tower.OrbitDegree.FusionFlag.grouped_multiplicities
#print axioms Tower.OrbitDegree.FusionFlag.second_output
#print axioms Tower.OrbitDegree.pivotal_unit_ratio
#print axioms Tower.OrbitDegree.unit_grouping
#print axioms Tower.OrbitDegree.FusionFlag.unit_crossing
#print axioms Tower.OrbitDegree.pivotal_entry
#print axioms Tower.OrbitDegree.pivotal_line
#print axioms Tower.OrbitDegree.right_block_line
#print axioms Tower.OrbitDegree.layer_right
#print axioms Tower.OrbitDegree.OrbitFlags.mono
#print axioms Tower.OrbitDegree.OrbitFlags.flagSupport_subset
#print axioms Tower.OrbitDegree.OrbitFlags.flagSupport_card
#print axioms Tower.OrbitDegree.OrbitFlags.translate
#print axioms Tower.OrbitDegree.flagSupport_second
#print axioms Tower.OrbitDegree.OrbitFlags.move
#print axioms Tower.OrbitDegree.OrbitFlags.discard
#print axioms Tower.OrbitDegree.OrbitFlags.after_discard
#print axioms Tower.OrbitDegree.OrbitFlags.row
#print axioms Tower.OrbitDegree.OrbitFlags.row_rank
#print axioms Tower.OrbitDegree.of_orbit_rows
#print axioms Tower.OrbitDegree.OrbitFlags.dvd_det
#print axioms Tower.OrbitDegree.of_orbit_determinants
#print axioms Tower.OrbitDegree.of_right_elimination
#print axioms fibonacciTest_of_cross
#print axioms movingNormTest_of_cross
#print axioms nonNaturalNormTest_of_cross
#print axioms divisibility_of_cross
#print axioms cross_generator_test_iff
#print axioms Tower.SignedElimination.of_no_mixed_pair
#print axioms Tower.SignedElimination.pair_denominator
#print axioms divisibility_of_prime_test
#print axioms minimal_test_iff
#print axioms MinimalObstruction.sibling_triple
#print axioms MinimalObstruction.survivors_generate
#print axioms MinimalObstruction.pair_generator
#print axioms Tower.of_ordinary_crossing
#print axioms Tower.actor_square
#print axioms Tower.actor_lower_bound
#print axioms Tower.pseudo_actor_square
#print axioms Tower.weak_pair_generators
#print axioms weak_minimal_pair_bound
#print axioms Palcoux.theorem11_intrinsic
#print axioms Palcoux.theorem11_of_configuration_covers
#print axioms integral_basis_at_place
#print axioms Reynolds.integral_basis
#print axioms MeridianExpansion.resolved
#print axioms IntegralTensors.sourceNorm
#print axioms WordCoordinates.endpointsOfOuter
#print axioms DiagonalObject.close_partialTrace
#print axioms DiagonalObject.contractive_of_filtrations
#print axioms ModuleLink.module_divisibility_of_oddTensor
#print axioms ordinary_iff_strong
#print axioms ColoredBraid.wordQuotient_existsUnique_iff
#print axioms ColoredBraid.gradedMul_assoc
#print axioms Hochschild.period_factors_supported
#print axioms ColoredBraid.exists_integral_form
#print axioms center_inverseTrace_meridian
#print axioms MeridianExpansion.integral_edge
#print axioms BlockFrame.exists_bounded
#print axioms SourceFrames.exists_coordinates_with_lifts
#print axioms WordCoordinates.scalarLifts_of_filtrations
#print axioms WordFrame.coordinates
#print axioms WordCoordinates.exists_projection_of_frame
#print axioms WordCoordinates.Gain.contractions
#print axioms hasContractiveDiagonal_of_coordinates
#print axioms Palcoux.theorem11_braided
#print axioms Palcoux.theorem11_pointed
#print axioms diagonal_action
#print axioms diagonal_sq
#print axioms isIntegral_of_bounded_diagonal
#print axioms hasContractiveDiagonal_of_expansion
#print axioms divisibility_of_local_traces
#print axioms BraidCoinvariants.braiding_mul
#print axioms Hochschild.boundaryOne_comp_boundaryTwo
#print axioms graded_divisibility_sqrt
#print axioms graded_divisibility_sqrt_of_braided
#print axioms ModuleLink.module_divisibility

-- Burciu and Palcoux, version 2
#print axioms TotalDegree.charge_data
#print axioms TotalDegree.example3_2
#print axioms TotalDegree.unbounded
#print axioms LocalChain.proposition91
#print axioms LocalChain.proposition91_braided
#print axioms LocalChain.kernelGrading_faithful
#print axioms LocalChain.grading_index
#print axioms LocalChain.adjoint_iff_all_gradings
#print axioms Local.internalHom_fpDim
#print axioms Local.internalEnd_fpDim
#print axioms Local.rectangular_fpDim
#print axioms Local.equation9_2
#print axioms Local.diagonal_fpDim
#print axioms LocalBlock.categorical_dimension_eq
#print axioms ModuleLink.squaredNorm_of_corner
#print axioms Local.orbit_iff_retract
#print axioms Local.stable_complement
#print axioms Local.orbitIndecomposable
#print axioms Local.projectedHom
#print axioms Palcoux.divisibility_of_proposition41
#print axioms Local.restricted_end
#print axioms Local.lemma10_1
#print axioms Local.theorem1_4_fp
#print axioms Local.theorem1_4_pseudoUnitary
#print axioms Local.corollary10_2_fp
#print axioms Local.local_fp
#print axioms Local.integer_quotient
#print axioms LocalTrace.module_trace_orbit
#print axioms LocalTrace.internalHomIso
#print axioms LocalTrace.theorem1_4
#print axioms LocalTrace.corollary10_2
#print axioms Local.theorem1_4
#print axioms Local.equation1_2
#print axioms LocalChain.localClasses_inclusions
#print axioms LocalChain.mem_localClasses_iff
#print axioms LocalChain.generated_adjoint_divisibility
#print axioms LocalChain.local_divisibility_of_dual_mem
#print axioms LocalChain.local_divisibility_braided
#print axioms LocalChain.local_dimension_symmetry
#print axioms Local.fpDim_orbit
#print axioms LocalBlock.generated_opposite_iff
#print axioms Local.opposite_local_fpDim
#print axioms LocalBlock.categoricalDim_orbit
#print axioms Local.fpDim_block_sum
#print axioms LocalBlock.categoricalDim_block_sum
#print axioms LocalBlock.opposite_local_categoricalDim
#print axioms LocalChain.chain_eq_generated
#print axioms LocalChain.proposition111
#print axioms CyclicExample.example112
#print axioms CyclicExample.two_factors

-- Fail if any exported declaration in the reader or its new mathematical
-- modules acquires a dependency outside Lean's standard logical axioms.
open Lean in
run_cmd do
  let env ← getEnv
  let roots := [`CatLib.FusionCategory.Frobenius, `papers.P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility,
    `papers.P20261216_Burciu_Palcoux_SmallIndices,
    `CatLib.CategoryTheory.Ind, `CatLib.CategoryTheory.Linear.ScalarExtension,
    `CatLib.CategoryTheory.Linear.MonoidalScalarExtension,
    `CatLib.NumberTheory.BoundedCoordinates, `CatLib.NumberTheory.BoundedPowers,
    `CatLib.NumberTheory.BoundedPowerSums, `CatLib.NumberTheory.IntegralPowerSums,
    `CatLib.NumberTheory.FinitePlaceTest, `CatLib.NumberTheory.FinitePlaceExtension,
    `CatLib.NumberTheory.FinitePlaceNonarchimedean,
    `CatLib.NumberTheory.PowerBounded, `CatLib.NumberTheory.TraceLattice,
    `CatLib.NumberTheory.UltrametricDeterminant]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (·.isPrefixOf mod) do continue
    for name in data.constNames do
      if (env.setExporting true).find? name |>.isNone then continue
      let axioms ← collectAxioms name
      for ax in axioms do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found for the Frobenius audit"
  logInfo m!"Checked axiom dependencies of {count} exported declarations."
