/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:33:08 +08:00
-/
module

public import CatLib.FusionCategory.Grading.NeutralRestriction
public import CatLib.FusionCategory.Center.RelativeAdjunction
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Dominance of restriction to the neutral center (EGNO 8.23.11)

Induction with the degree-one supported family embeds a central object of
the neutral category into the restriction of absolute induction. The latter
has neutral carrier since each summand has degree g · 1 · g⁻¹.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "B" => γ.Component 1
local notation "P" => γ.component k C 1

/-- The degree-one simple labels form a tensor subcategory. -/
def neutralSimpleClasses : ClosedSimpleClasses k C where
  mem i := γ.degree i = 1
  unit := γ.degree_unit
  dual i hi := by
    let := simple_rightDual k i.rep
    apply (γ.component_simple_rep 1 _).mp
    exact (P).prop_of_iso (SimpleClass.repOfIso (i.repᘁ : C)).symm
      (γ.neutral_rightDual ((γ.component_simple_rep _ _).mpr hi))
  mul i j l hi hj nz := by
    have h : (fusionPositiveBasis (C := C) k).coeff i j l ≠ 0 := by
      change (fusionClassBasis k).repr ((fusionClassBasis k) i * (fusionClassBasis k) j) l ≠ 0
      rw [fusionClassBasis_mul_coeff]
      exact_mod_cast nz
    simpa [hi,hj] using γ.mul_degree i j l h

/-- The full induction of a neutral carrier still belongs to the centralizer. -/
theorem neutral_induction {V : C} (v : (P) V) : γ.neutralCarriers (centralInductionObj k V) := by
  change (P) (inductionEnd V)
  apply (P).prop_of_isLimit_fan (biproduct.isLimit _)
  intro i
  have a := (γ.component_simple_rep (γ.degree i) i).mpr rfl
  simpa using γ.tensor_support (γ.tensor_support a v) (γ.rightDual_support a)

/-- Restricting half-braidings from the centralizer to the neutral
category is dominant, already by subobjects of absolute induction. -/
theorem neutralRestriction_dominant : IsDominant γ.neutralRestriction := by
  intro Z
  let S := γ.neutralSimpleClasses
  let R : RelativeCenter S.property.ι := (RelativeCenter.push S.property.ι).obj Z
  let I := centralInductionObj k Z.1.obj
  let N : γ.neutralCarriers.FullSubcategory := ⟨I, γ.neutral_induction Z.1.property⟩
  let f := relativeLift R (𝟙 R.1)
  let h : Z ⟶ γ.neutralRestriction.obj N := {
    f := (P).homMk f
    comm T := by
      apply ObjectProperty.hom_ext
      have z := relativeLift_comm R (𝟙 R.1) T
      change f ▷ T.obj ≫ (I.2.β T.obj).hom =
        (𝟙 _ ≫ (Z.2.β T).hom.hom ≫ 𝟙 _) ≫ T.obj ◁ f at z
      change f ▷ T.obj ≫ (I.2.β T.obj).hom = (Z.2.β T).hom.hom ≫ T.obj ◁ f
      simpa only [Category.id_comp, Category.comp_id] using z }
  have split : f ≫ endCounit k Z.1.obj = 𝟙 R.1 := by
    have eq := (relativeInductionHomEquiv R (V := R.1)).left_inv (𝟙 R.1)
    change (relativeInductionLift R (𝟙 R.1) ≫ (relativeInductionRetract k S R.1).i).f ≫ _ = _ at eq
    rwa [relativeInductionLift_incl] at eq
  have : Mono f := mono_of_mono_fac split
  have : Mono h := (Center.forget B).mono_of_mono_map
    ((P).ι.mono_of_mono_map (inferInstanceAs (Mono f)))
  exact ⟨N,Z,h,𝟙 _,inferInstance,inferInstance⟩

end CatLib.FusionGrading

