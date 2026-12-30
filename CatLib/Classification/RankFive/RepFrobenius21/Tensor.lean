/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:12:01 +08:00
-/
module

public import CatLib.Classification.RankFive.RepFrobenius21.Classes
public import CatLib.FusionCategory.Grading.PrimeProduct
public import CatLib.FusionCategory.Grothendieck.RealizationResize
public import CatLib.FusionCategory.Grothendieck.CategoryRelabeling
import CatLib.FusionCategory.FusionCategoryIntegrality

/-! # Tensor rigidity in rank five and dimension twenty-one

Starting with a fusion category alone, the three invertibles lift to a
central Tannakian subcategory. De-equivariantization has seven simple
lines. Two nonlinear simples cannot cover the six nonidentity lines by
orbits of size at most two, so a moved square forces the associator of
the quotient to split. The resulting symmetry yields the ordinary
representation category of the nonabelian group of order twenty-one.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepFrobenius21
open CategoryTheory MonoidalCategory FusionTable TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 960000

local notation "Frob" => IntegralRule.repFrobenius21
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

section
variable {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (Frob).table)
include h

theorem unitOrder : Nat.card (Skeleton C)ˣ = 3 :=
  (ClosedSimpleClasses.card_units_of_marking ℂ e (fun i => (Frob).degrees i = 1)
    ((Frob).invertible_iff h)).trans (by decide +kernel)

/-- A symmetry for the given tensor category, without assuming any braiding. -/
theorem admits_symmetry : Nonempty (SymmetricCategory C) :=
  support.symmetric_of_prime_product h Nat.prime_three (by decide : Nat.Prime 7)
    (by decide) (by decide) (by decide) (unitOrder h) ((Frob).total h)

/-- The full tensor normal form, in arbitrary object and morphism universes. -/
theorem tensor_normal_form : IsTensorEquivalent ℂ C (FDRep ℂ (Frob).group) := by
  obtain ⟨sym⟩ := admits_symmetry h
  exact ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr (braided_normal_form h)).isTensorEquivalent

end

/-- Recognition by the unnumbered fusion rule. -/
theorem tensor_iff_relabels :
    IsTensorEquivalent ℂ C (FDRep ℂ (Frob).group) ↔ Relabels (categoryRule ℂ C) (Frob).table := by
  rw [relabels_iff_exists_categoryTable]
  constructor
  · intro eq
    obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp eq
    exact ⟨_,((Frob).ribbon.toRealization.ofEquivalence E).table_eq⟩
  · rintro ⟨e,h⟩
    exact tensor_normal_form h

/-- Rank and global Frobenius–Perron dimension alone determine this
tensor category. Integrality follows from odd dimension. -/
theorem tensor_iff_rank_dimension :
    IsTensorEquivalent ℂ C (FDRep ℂ (Frob).group) ↔
      Nat.card (SimpleClass C) = 5 ∧ fusionGlobalFPDim (C := C) ℂ = 21 := by
  rw [tensor_iff_relabels]
  constructor
  · intro rel
    obtain ⟨e,h⟩ := rel.exists_categoryTable
    exact ⟨(Nat.card_congr e.symm).trans (Nat.card_fin _),((Frob).total h).trans (by norm_num
      [IntegralRule.order])⟩
  rintro ⟨rank,dim⟩
  have int := isIntegralFusion_of_odd_globalFPDim (C := C) ℂ (n := 21)
    ⟨10,rfl⟩ (by simpa using dim)
  obtain ⟨r,⟨ord,rel⟩,_⟩ := Integral.classification_order rank int
  have eq : r = (Frob) := IntegralRule.order_injective (Nat.cast_injective (R := ℝ)
    (ord.symm.trans (dim.trans (by norm_num [IntegralRule.order]))))
  subst r
  rcases rel with h|⟨h,_⟩|⟨h,_⟩
  · exact h
  · contradiction
  · contradiction

end CatLib.RankFive.RepFrobenius21
