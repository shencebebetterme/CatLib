/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:43:53 +08:00
-/
module

public import CatLib.FusionCategory.Core.Characteristic
public import CatLib.FusionCategory.Grading.SolvableExtension
public import CatLib.FusionCategory.Grading.NilpotentSubcategory
public import CatLib.FusionCategory.Grading.TwoPrimeCentralizer

/-! # Cyclic towers for nilpotent braided categories and nonfaithful solvable gradings -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option maxHeartbeats 700000
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C]

section
variable [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
open ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory ClosedSimpleClasses.finiteSub

/-- The universal grading at every stage is abelian, so an arbitrary
nilpotent braided fusion category has a tower of prime cyclic extensions. -/
theorem ClosedSimpleClasses.cyclic_tower (nil : IsNilpotentFusion C)
    (S : ClosedSimpleClasses k C) : CyclicallyNilpotentSubcategory S.property := by
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    let := SimpleClass.fintype k S.Category
    let U := fusionUniversalGradingGroup k S.Category
    let d := fusionUniversalGrading k S.Category
    have full := fusionUniversalGrading_faithful k S.Category
    cases subsingleton_or_nontrivial U
    case inl =>
      rw [S.property_eq_units_of_trivial_grading nil,← tensorSerreClosure_unit k]
      exact .trivial
    case inr =>
      let : Finite U := fusionUniversalGradingGroup_finite k S.Category
      let : IsMulCommutative U := (fusionBasedRingData (C := S.Category) k).faithfulGrading_isMulCommutative
        (fusionBasedRingData_isFusion k).2 d full (fusionClassBasis_comm k)
      obtain ⟨r,hr,f,surj⟩ := exists_prime_cyclic_quotient U
      let g : FusionGrading k S.Category (Multiplicative (ZMod r)) :=
        ⟨f ∘ d.degree,fun i j l h => (congrArg f (d.mul_degree i j l h)).trans (map_mul ..)⟩
      let := Fact.mk hr
      have hg : Function.Surjective g.degree := surj.comp full
      have lt : S.neutralLabels g < S := by
        refine lt_of_le_not_ge (fun _ h => h.1) ?_
        intro le
        have eq := S.neutral_fpDim g hg
        rw [Fintype.card_multiplicative,ZMod.card] at eq
        have b := strictMono_fpDim.monotone le
        exact (lt_mul_of_one_lt_left (S.neutralLabels g).fpDim_pos
          (show (1 : ℝ) < r by exact_mod_cast hr.one_lt)).not_ge (eq ▸ b)
      exact .extension (ih _ lt) S.isTensor (S.neutral_cyclicExtension g hr.pos hg)

end

/-- Extend a cyclic tower along a grading with solvable group. Restricting
to the image of the degree homomorphism removes any faithfulness assumption. -/
theorem FusionGrading.cyclic_tower [FusionCategory k C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (γ : FusionGrading k C G)
    (t : CyclicallyNilpotentSubcategory (⊤ : ObjectProperty (γ.Component 1))) :
    CyclicallyNilpotentSubcategory (⊤ : ObjectProperty C) := by
  let R := fusionPositiveBasis (C := C) k
  let f := γ.lift R
  let δ : FusionGrading k C f.range :=
    ⟨fun i => ⟨γ.degree i,R.universalGrading.degree i,γ.lift_degree R i⟩,fun i j l h => Subtype.ext (γ.mul_degree i j l h)⟩
  have surj : Function.Surjective δ.degree := by
    rintro ⟨_,u,rfl⟩
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C u
    exact ⟨i,Subtype.ext (γ.lift_degree R i).symm⟩
  have eq : δ.component k C 1 = γ.component k C 1 := by
    funext X
    exact propext ⟨fun h i e => congrArg Subtype.val (h i e),fun h i e => Subtype.ext (h i e)⟩
  apply δ.cyclicallyNilpotent_of_solvable surj
  rw [eq]
  let e : γ.Component 1 ≌ γ.Component 1 := .refl
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.functor.Monoidal := inferInstanceAs (𝟭 (γ.Component 1)).Monoidal
  let : e.functor.Linear k := inferInstanceAs ((𝟭 (γ.Component 1)).Linear k)
  have h := (TensorConstituents.ofFunctor k (γ.neutralInclusion e)).cyclicTower t
  rwa [γ.image_neutralInclusion e] at h

end CatLib
