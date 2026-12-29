/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:34:28 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.Model
public import CatLib.Classification.RankFive.RepS4.Subcategory
public import CatLib.Classification.RankFive.RepS4.Marking
public import CatLib.FusionCategory.Pointed.Braided.MarkedComparison
import CatLib.FusionCategory.Pointed.UnitCount
import CatLib.TensorCategory.SimpleGroup.Laws
import CatLib.FusionCategory.Grading.PrimeSquare
import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

/-! # Recovering the triangle action from any braiding on the S₄ rule

The three smaller simples form a transparent Tannakian subcategory
of dimension six. The quotient is a pointed category of dimension four.
The Gram matrix forbids fixed nonunit degrees. The rotational subgroup
must then act freely on the three nonunit degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4
open CategoryTheory MonoidalCategory LowRankPointed PointedBraiding AbelianThreeCocycle
open RankFour.RepA4
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
open CategoricalGroupAction EquivariantObject Deequivariantization
set_option maxRecDepth 4000

theorem rotations_free {H : Type*} [CommGroup H] [Finite H] (ρ : Triangle →* MulAut H)
    (size : Nat.card H = 4) (fixed : ∀ a, (∀ g, ρ g a = a) → a = 1)
    (g : Three) (a : H) (ha : a ≠ 1) (fix : ρ (rotations g) a = a) : g = 1 := by
  by_contra ng
  have criterion (x : H) (r : ∀ u, ρ (rotations u) x = x) (s : ρ mirror x = x) : x = 1 := by
    apply fixed x
    intro v
    obtain ⟨u,rfl|rfl⟩ := decompose v
    · exact r u
    · rw [map_mul,MulAut.mul_apply,s,r]
  have rot (v : Three) : ρ (rotations v) a = a := by
    have cases : ∀ u v : Three, u ≠ 1 → v = 1 ∨ v = u ∨ v = u*u := by decide +kernel
    rcases cases g v ng with rfl|rfl|rfl
    · simp
    · exact fix
    · rw [map_mul,map_mul,MulAut.mul_apply,fix,fix]
  have prod : a * ρ mirror a = 1 := by
    apply criterion
    · intro v
      have eq : ∀ u, rotations u * mirror = mirror * rotations u⁻¹ := by decide +kernel
      rw [map_mul,rot,← MulAut.mul_apply,← map_mul,eq,map_mul,MulAut.mul_apply,rot]
    · rw [map_mul,← MulAut.mul_apply,← map_mul,show mirror * mirror = 1 by decide +kernel]
      simpa using mul_comm (ρ mirror a) a
  have inv : ρ mirror a = a⁻¹ := eq_inv_of_mul_eq_one_right prod
  have fourth : a ^ 4 = 1 := by rw [← size]; exact pow_card_eq_one'
  have square : a ^ 2 = 1 := by
    apply criterion
    · intro v
      rw [map_pow,rot]
    · rw [map_pow,inv,inv_pow]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact fourth)
  exact ha (criterion _ rot (inv.trans (inv_eq_of_mul_eq_one_right (by rwa [← sq]))))

section
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = RankFive.table .repS4)
include h

theorem braided_model :
    ∃ b, Nonempty (LinearBraidedEquivalence ℂ C (Model b)) := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨D,cat,fus,J,br,ad,l,f,dom,r,_,m⟩ := quotient_of_recognition
    Triangle (triangle h) (transparent h) (tannakian h) (mass h) (recognizes h)
  have d : fusionGlobalFPDim (C := D) ℂ = 4 := by
    rw [m,order, IntegralRule.repS4.total h]
    norm_num [IntegralRule.order]
  have int := (IntegralRule.invariants (r := .repS4)
    (show FusionTable.Relabels (categoryRule ℂ C) (RankFive.table .repS4) by
      rw [← h]
      exact (categoryTable_relabels ℂ e).symm)).2.1
  let := SimpleClass.fintype ℂ D
  have pt : IsPointedTensorCategory (C := D) := by
    apply FusionGrading.pointed_of_integral_prime_square Nat.prime_two _
      ((integral_iff_of_dominant ℂ J dom).mp int)
    norm_num [d]
  obtain ⟨action,tensor,braid,F,lin,mon,_,_⟩ := r
  let E : LinearBraidedEquivalence ℂ C (EquivariantObject Triangle D) :=
    { equiv := F, braided := mon, additive := Functor.additive_of_preserves_binary_products _,
      linear := lin }
  have rk : Nat.card (SimpleClass (EquivariantObject Triangle D)) = 5 := by
    rw [← Nat.card_congr (SimpleClass.equivOfEquivalence F),← Nat.card_congr e,Nat.card_fin]
  let := PointedFusionCategory.ofExisting ℂ D pt
  let := finiteUnits ℂ D
  have size : Nat.card (Skeleton D)ˣ = 4 := by
    exact_mod_cast ((pointed_iff_card_units ℂ).mp pt).trans d
  have fixed (a : (Skeleton D)ˣ) (fix : ∀ g, unitAction ℂ Triangle D g a = a) : a = 1 := by
    let hx := units_groupOfSimples ℂ D
    let := hx.simple a
    let x := SimpleClass.of (rep a)
    let p : x.rep ≅ rep a := SimpleClass.repOfIso _
    have u : x = fusionUnitClass ℂ := by
      apply fixed_eq_unit_of_order_six card rk
      intro g
      have z := unitActionIso ℂ Triangle D g a
      rw [fix] at z
      exact ⟨(act D g).mapIso p ≪≫ z ≪≫ p.symm⟩
    rw [u] at p
    exact hx.eq_of_iso (p.symm ≪≫ fusionUnitClassRepIso ℂ ≪≫
      (hx.unit_iso hx.simple_unit).some.symm)
  obtain ⟨b,w,form,eq⟩ := marking (unitAction ℂ Triangle D) (fusionForm ℂ D) size
    (rotations_free _ size fixed) (unitAction_isometry ℂ Triangle D)
  obtain ⟨M⟩ := (symmetry b).comparison_units w form eq
  exact ⟨b,⟨E.trans M.symm⟩⟩

end

end CatLib.RankFive.RepS4
