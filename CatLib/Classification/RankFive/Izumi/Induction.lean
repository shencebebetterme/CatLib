/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:02 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.CentralRestrictions
public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.Models.RankFive.Verification

/-! # The restriction Gram matrix of the equivariantized Izumi–Xu row -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => table Model.izumiEquivariantization
private def gram (i j : Fin 5) : ℕ := ∑ l, ∑ k, T i l k * T l j k

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
local notation "L" => SimpleClass (Center C)

/-- Multiplicities in the forgetful image of a simple label. -/
def restriction (e : Fin 5 ≃ SimpleClass C) (z : L) : Row :=
  fun i => Restriction.coeff z (e i)

include h

theorem unit_label : e 0 = fusionUnitClass ℂ := ((table_laws .izumiEquivariantization).simple_labels ℂ e h).1

theorem dimension (i : Fin 5) : fusionFPDim ℂ (e i).rep = extremalDimension i := by
  rw [← categoryTable_fpDim ℂ e i,h,extremal_character.fpDim_eq]

theorem vacuum_restriction (z : L) : restriction e z 0 = Restriction.vacuum z := by
  rw [restriction,unit_label h]
  rfl

variable [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)]
    [Fintype (SimpleClass (Center C))]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem size_of_object (A : C) : fusionFPDim ℂ A =
    size (fun i => Module.finrank ℂ ((e i).rep ⟶ A)) := by
  rw [fusionFPDim_sum_simples,← e.sum_comp]
  simp only [dimension h]
  norm_num [size,light,heavy,heavyDim,Fin.sum_univ_five,
    extremalDimension,extremalCoordinates,Zsqrtd.toReal_apply]
  ring

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem restricted_size (z : L) : fusionFPDim ℂ z.rep.1 = size (restriction e z) :=
  size_of_object h z.rep.1

omit [Fintype (SimpleClass (Center C))] in
theorem central_size (z : L) : fusionFPDim ℂ z.rep = size (restriction e z) := by
  let : FusionCategory ℂ (Center C) := FusionCategory.ofExisting ℂ _
  rw [← fusionFPDim_map ℂ (Center.forget C) (fun _ _ => Iso.refl _) (Iso.refl _)]
  exact restricted_size h z

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem unit_restriction :
    let r := restriction e (fusionUnitClass ℂ)
    light r = 1 ∧ heavy r = 0 ∧ weight r = 1 := by
  have a (i : Fin 5) : restriction e (fusionUnitClass ℂ) i = if i = 0 then 1 else 0 := by
    let v := (Center.forget C).mapIso (fusionUnitClassRepIso ℂ)
    have q : (fusionUnitClass (C := Center C) ℂ).rep.1 ≅ (e 0).rep := by
      rw [unit_label h]
      exact v ≪≫ (fusionUnitClassRepIso ℂ).symm
    unfold restriction Restriction.coeff
    rw [(Linear.homCongr ℂ (Iso.refl _) q).finrank_eq,simpleClass_hom_finrank]
    simp
  simp [light,heavy,weight,a]

private theorem gram_eq (i j : Fin 5) :
    ∑ z : L, restriction e z i * restriction e z j = gram i j := by
  have g := induction_gram_numbered e i j
  rw [h] at g
  exact g

theorem cross_bound (z : L) : restriction e z 0 * restriction e z 1 ≤ 1 := by
  have g := gram_eq h 0 1
  rw [show gram 0 1 = 1 by decide] at g
  exact (Finset.single_le_sum (f := fun z => restriction e z 0 * restriction e z 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans g.le

private theorem integer_gram (i j : Fin 5) :
    ∑ z : L, (restriction e z i : ℤ) * restriction e z j = gram i j := by
  exact_mod_cast gram_eq h i j

theorem weight_norm : ∑ z : L, weight (restriction e z) ^ 2 = 8 := by
  simp only [weight,sq,sub_mul,mul_sub,Finset.sum_sub_distrib,integer_gram h]
  decide

theorem difference_norm : ∑ z : L, difference (restriction e z) ^ 2 = 8 := by
  simp only [difference,sq,sub_mul,mul_sub,Finset.sum_sub_distrib,integer_gram h]
  decide

theorem weight_vacuum : ∑ z : L, weight (restriction e z) * restriction e z 0 = 4 := by
  simp only [weight,sub_mul,Finset.sum_sub_distrib,integer_gram h]
  decide

theorem weight_doublet : ∑ z : L, weight (restriction e z) * restriction e z 2 = 0 := by
  simp only [weight,sub_mul,Finset.sum_sub_distrib,integer_gram h]
  decide

theorem weight_orthogonal : ∑ z : L, weight (restriction e z) * difference (restriction e z) = 0 := by
  simp only [weight,difference,sub_mul,mul_sub,Finset.sum_sub_distrib,integer_gram h]
  decide

end CatLib.RankFive.Izumi
