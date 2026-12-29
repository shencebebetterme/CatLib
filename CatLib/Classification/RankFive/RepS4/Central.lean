/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:24:33 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.SymmetricRecognition
public import CatLib.FusionCategory.Braid.ConstantTwist
public import CatLib.FusionCategory.Braid.CommonBoson
public import CatLib.Modular.PositiveTwist

/-! # The transparent triangle subcategory of the symmetric-group rule

The sign fixes the degree-two simple and interchanges the degree-three
simples. It is transparent by diagonal support. Thus the two degree-three
twists agree, making their product with the degree-two simple a product
with constant channel twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

local notation "R" => IntegralRule.repS4

theorem support : (R).table.DiagonalSupport := (R).diagonal (by decide) (by decide)

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

theorem central_line (X : C) : Centralizes (e 1).rep X := by
  have inv := ((R).invertible_iff h 1).mpr (by decide)
  have tr : (centralizerClasses ℂ (⊤ : ObjectProperty C)).mem (e 1) :=
    support.transparent h inv
  exact tr X trivial

theorem line_twist (r : RibbonStructure C) : twistScalar ℂ r (e 1) = 1 :=
  DegreeTwo.twist_one r (((R).invertible_iff h 1).mpr (by decide))
    (central_line h _) ((R).tensor_line h 1 2 2 (by decide) (by decide)).some

theorem triplet_twists (r : RibbonStructure C) :
    twistScalar ℂ r (e 4) = twistScalar ℂ r (e 3) := by
  have eq := scalarTwist_tensor r (central_line h _)
    (twistScalar_smul_id ℂ r (e 1)).symm (twistScalar_smul_id ℂ r (e 3)).symm
  rw [line_twist h,one_mul] at eq
  exact twistScalar_of_iso r _ ((R).tensor_line h 1 3 4 (by decide) (by decide)).some.symm eq

theorem central_doublet (X : C) : Centralizes (e 2).rep X := by
  obtain ⟨r, _⟩ := (R).exists_positive h
  have scalar : HasScalarDoubleBraiding ℂ (e 2).rep (e 3).rep := by
    apply hasScalarDoubleBraiding_of_constant_twist r.toBraidingTwist (Vafa.twistUnit ℂ r (e 3))
    intro z occ
    obtain ⟨j,rfl⟩ := e.surjective z
    change categoryTable ℂ e 2 3 j ≠ 0 at occ
    rw [h] at occ
    have pair : ∀ i, (R).table 2 3 i ≠ 0 → i = 3 ∨ i = 4 := by decide
    rcases pair j occ with rfl | rfl
    · rfl
    · exact Units.ext (triplet_twists h r)
  refine (transparent_iff_simple ℂ _).mpr ?_ X trivial
  intro z
  obtain ⟨j,rfl⟩ := e.surjective z
  by_cases sign : j = 1
  · subst j
    exact (central_line h _).symm
  apply centralizes_adjoint_entry scalar
  have dual : e 3 = fusionDualClass ℂ (e 3) := ((R).laws.simple_labels ℂ e h).2 3
  rw [← dual]
  change categoryTable ℂ e 3 3 j ≠ 0
  rw [h]
  exact (by decide : ∀ j, j ≠ 1 → (R).table 3 3 j ≠ 0) j sign

end CatLib.RankFive.RepS4
