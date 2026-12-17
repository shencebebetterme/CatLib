/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Unit

public import CatLib.TensorCategory.Pivotal.SelfDualLifts

/-! # A canonical fourth-duality candidate in rank two

Self-duality selects a unique double-dual component on every complex simple.
Extending these components naturally and squaring gives a specified fourth
duality. The self-dual cup is positive for this choice, without any sign
assumption. Its tensor compatibility is the remaining pivotal-operator
involution theorem. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib CatLib.FusionCenter

namespace CatLib.RankTwo

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance 2000] RightRigidCategory.rightDual

include h in
/-- The natural extension is specified on every simple object and every
self-duality. -/
theorem exists_selfDual_extension :
    ∃ p : 𝟭 C ≅ doubleDual C, ∀ (X : C) [Simple X] (e : X ≅ Xᘁ),
      p.hom.app X = (selfDualLift e).hom := by
  let F := doubleDual C
  let : F.Linear ℂ := ⟨fun f r => doubleDual_map_smul r f⟩
  let : F.Additive := ⟨by
    intro _ _ f g
    have hadd {A B : C} (a b : A ⟶ B) : (a + b)ᘁ = aᘁ + bᘁ := by
      simp [rightAdjointMate, Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg rightAdjointMate (hadd f g)).trans (hadd _ _)⟩
  let u (i : SimpleClass C) := (object_selfDual ℂ h i.rep).some
  obtain ⟨p, hp⟩ := exists_natIso_extending_simples ℂ (F := F) (fun i => selfDualLift (u i))
  refine ⟨p, fun X _ e => ?_⟩
  let i := SimpleClass.of X
  let g := SimpleClass.repOfIso X
  apply (cancel_epi g.hom).mp
  have hn : g.hom ≫ p.hom.app X = p.hom.app i.rep ≫ F.map g.hom := p.hom.naturality g.hom
  rw [hn, hp i, selfDualLift_unique (u i) (transportSelfDuality g e)]
  exact (selfDualLift_transport g e).symm

/-- The natural double-dual isomorphism selected by the self-dual simple objects. -/
def rankTwoSelfDualExtension : 𝟭 C ≅ doubleDual C :=
  (exists_selfDual_extension h).choose

theorem rankTwoSelfDualExtension_simple (X : C) [Simple X] (e : X ≅ Xᘁ) :
    (rankTwoSelfDualExtension h).hom.app X = (selfDualLift e).hom :=
  (exists_selfDual_extension h).choose_spec X e

/-- Squaring the component gives a natural candidate for the Radford isomorphism. -/
def rankTwoFourthDual : 𝟭 C ≅ doubleDual C ⋙ doubleDual C :=
  rankTwoSelfDualExtension h ≪≫ (Functor.leftUnitor (doubleDual C)).symm ≪≫
    Functor.isoWhiskerRight (rankTwoSelfDualExtension h) (doubleDual C)

/-- The distinguished normalized lift of each object. -/
def rankTwoLift (X : C) : NormalizedLift X ((rankTwoFourthDual h).app X) :=
  ⟨(rankTwoSelfDualExtension h).app X, by simp [rankTwoFourthDual]⟩

theorem rankTwoLift_unit :
    (rankTwoLift h (𝟙_ C)).1.hom = (doubleDualUnit (C := C)).hom := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact rankTwoSelfDualExtension_simple h _ (unitRightDual (C := C)).symm

theorem rankTwoLift_unit_dimension :
    FusionCenter.quantumDimension ℂ (rankTwoLift h (fusionUnitClass (C := C) ℂ).rep).1.hom = 1 := by
  let g := fusionUnitClassRepIso (C := C) ℂ
  have hn : g.hom ≫ (rankTwoLift h (𝟙_ C)).1.hom =
      (rankTwoLift h (fusionUnitClass (C := C) ℂ).rep).1.hom ≫ (doubleDual C).map g.hom :=
    (rankTwoSelfDualExtension h).hom.naturality _
  rw [FusionCenter.quantumDimension_conjugate ℂ g _ _ hn, rankTwoLift_unit]
  change (TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (leftQuantumTrace _) = _
  rw [leftQuantumTrace_doubleDualUnit, map_one]

/-- The self-dual cup supplies the required positive vector from the unit
representative into the tensor square of any simple object. -/
theorem rankTwoLift_positive_cup (X : C) [Simple X] (e : X ≅ Xᘁ) :
    ∃ a : (fusionUnitClass (C := C) ℂ).rep ⟶ X ⊗ X, a ≠ 0 ∧
      a ≫ ((rankTwoLift h X).1.hom ⊗ₘ (rankTwoLift h X).1.hom) ≫ (doubleDualTensor X X).hom =
        (rankTwoLift h (fusionUnitClass (C := C) ℂ).rep).1.hom ≫ (doubleDual C).map a := by
  let g := fusionUnitClassRepIso (C := C) ℂ
  refine ⟨g.hom ≫ selfDualCup e, fun hzero => FusionCenter.selfDualCup_ne_zero ℂ e ?_, ?_⟩
  · simpa using (g.inv ≫= hzero)
  · let p := rankTwoSelfDualExtension h
    have hn : g.hom ≫ (doubleDualUnit (C := C)).hom =
        p.hom.app (fusionUnitClass (C := C) ℂ).rep ≫ (doubleDual C).map g.hom := by
      rw [← rankTwoLift_unit h]
      exact p.hom.naturality g.hom
    change (g.hom ≫ selfDualCup e) ≫ (p.hom.app X ⊗ₘ p.hom.app X) ≫ _ =
      p.hom.app _ ≫ (doubleDual C).map _
    rw [show p.hom.app X = _ from rankTwoSelfDualExtension_simple h X e, Category.assoc,
      selfDualCup_intertwines, ← Category.assoc, hn, Category.assoc, Functor.map_comp]
    rfl

/-- With canonical simple components, rank-two spherical descent needs the
tensor compatibility of their fourth dual and the ENO dimension divisibility. -/
theorem spherical_of_canonical_fourthDual_and_quotient
    (hδ : FourthDualTensorCompatible (rankTwoFourthDual h))
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ) :
    let d := FusionCenter.quantumDimension ℂ (rankTwoLift h x.rep).1.hom
    let u : ℂ := simpleDimension (fusionMultiplicity ℂ x.rep x.rep x.rep)
    IsIntegral ℤ ((1 + d ^ 2) / (1 + u ^ 2)) → AdmitsSphericalStructure C := by
  let e := (object_selfDual ℂ h x.rep).some
  obtain ⟨a, ha, hcup⟩ := rankTwoLift_positive_cup h x.rep e
  exact spherical_of_duality_channel_and_quotient hδ (fun i => rankTwoLift h i.rep) h x hx
    (rankTwoLift_unit_dimension h) a ha hcup

end CatLib.RankTwo
