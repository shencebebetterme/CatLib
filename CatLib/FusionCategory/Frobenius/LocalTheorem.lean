/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:43:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDivisibility
public import CatLib.FusionCategory.Frobenius.LocalTraceDivisibility
public import CatLib.FusionCategory.Frobenius.ReferenceReduction

/-! # Local divisibility, Burciu and Palcoux 2612.01644v2

This reduction of Theorem 1.4 and (1.2) uses a restricted graded corner.
`ParityDivisibility` constructs the corner directly for the proof in §10.2.
See `theorem1_4_fp` for the independent FP branch.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


open BlockMorita External
open scoped CatLib.SerreSubcategory CatLib.Frobenius.LocalBlock
attribute [local instance] blockFusion diagonalPreadditive ClosedSimpleClasses.fusionCategory
variable (eg : EsnaultGroechenig) (pure : PureBraids)
  (sec : OrderedForms) (inj : OrderedBoundary)

include eg pure sec inj

/-- Theorem 1.4. The inclusion is in the lattice of fusion subcategories
of the left diagonal, with no distinctness assumption on the two endpoints. -/
theorem theorem1_4 {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}
    [Fintype (SimpleClass (Block u u))] (E : ClosedSimpleClasses ℂ (Block u u))
    {J : A} [Simple J] (hj : block u v J) (h : generated (LocalTrace.blockEnd hj) ≤ E)
    (s : J ≅ (doubleDual A).obj J)
    (corner : LocalTrace.OrbitCorner E.Category
      (LocalTrace.underlying_end E hj ((generated_le_iff E _).mp h)) s)
    (t : ∀ i : SimpleClass E.Category, i.rep ≅ (doubleDual _).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t ^ 2 / blockNormOfIso ℂ u v s) ∧
    (StrongFrobenius E.Category →
      IsIntegral ℤ (E.fpDim / Real.sqrt (fusionFPDim ℂ (LocalTrace.blockEnd hj)))) := by
  have mem := (generated_le_iff E _).mp h
  let K : Block u v := ⟨J,hj⟩
  let : Simple K := @LocalBlock.simple _ _ _ _ _ u v K (inferInstanceAs (Simple J))
  exact ⟨LocalTrace.theorem1_4 (Palcoux.divisibility_of_references eg pure sec inj)
    E hj mem s corner t, theorem1_4_fp u v E K mem⟩

/-- Equation (1.2) with its FP counterpart for the actual generated
subcategory. The expression uses a positive real square root. -/
theorem equation1_2 {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (X : C) [Simple X] (s : X ≅ (doubleDual C).obj X)
    (corner : LocalTrace.OrbitCorner (generated (X ⊗ (Xᘁ : C))).Category
      (mem_generated (X ⊗ (Xᘁ : C))) s)
    (t : ∀ i : SimpleClass (generated (X ⊗ (Xᘁ : C))).Category, i.rep ≅ (doubleDual _).obj i.rep) :
    IsIntegral ℤ (categoricalDimOfIso ℂ t / (Real.sqrt (squaredNormOfIso ℂ s).re : ℂ)) ∧
    (StrongFrobenius (generated (X ⊗ (Xᘁ : C))).Category →
      IsIntegral ℤ ((generated (X ⊗ (Xᘁ : C))).fpDim / fusionFPDim ℂ X)) :=
  ⟨LocalTrace.equation1_2 (Palcoux.divisibility_of_references eg pure sec inj) s corner t,local_fp X⟩

end CatLib.Frobenius.Local
