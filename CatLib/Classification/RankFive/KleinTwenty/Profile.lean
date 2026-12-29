/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:00:51 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Catalog
public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.FusionCategory.Center.NumberedInductionGram
public import CatLib.FusionCategory.Grading.CentralPointed
public import CatLib.FusionCategory.NearIntegral.Table

/-! # The hypothetical Klein near-group category of dimension twenty

The three nonidentity lines are involutions. We will use their lifts
to the center and the exceptional row to exclude this table without
assuming a braiding on the original category.

This gives a direct argument for the maximal-group exclusion used in
S. Palcoux, hexagon 2611.00986v3, §8, p. 16.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.KleinTwenty
open CategoryTheory MonoidalCategory ClosedSimpleClasses FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

local notation "T" => Integral.Residual.klein20.record.rule
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T)

local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "X" => e 4
local notation "P" => invertibles ℂ C
local notation "L" => SimpleClass (Center C)
local notation "Z" => invertibles ℂ (Center C)

theorem laws : (T).Laws 0 id := by decide +kernel

theorem diagonal : (T).DiagonalSupport := by
  intro i
  exact ⟨4,(by decide +kernel : ∀ j, (T) j 4 4 ≠ 0) i⟩

include h

theorem unit : e 0 = u := (laws.simple_labels ℂ e h).1

theorem near : IsNearIntegralAt ℂ (X) :=
  laws.nearIntegralAt e h 4 (by decide) (by decide +kernel)

theorem kappa : fusionMultiplicity ℂ (X).rep (X).rep (X).rep = 3 := by
  change categoryTable ℂ e 4 4 4 = 3
  rw [h]
  decide +kernel

theorem dimension_one (i : I) (ne : i ≠ X) : fusionFPDim ℂ i.rep = 1 := by
  let := Fintype.ofEquiv (Fin 5) e
  rw [(near h).fusion_natural ne]
  obtain ⟨j,rfl⟩ := e.surjective i
  change (categoryTable ℂ e j 4 4 : ℝ) = 1
  rw [h,(by decide +kernel : ∀ j, j ≠ 4 → (T) j 4 4 = 1) j
    (fun t => ne (congrArg e t)),Nat.cast_one]

variable [Fintype (SimpleClass C)]

omit h in
theorem rank (e : Fin 5 ≃ I) : Fintype.card I = 5 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

theorem ordinary_mass :
    ∑ i ∈ Finset.univ.erase (X), fusionFPDim ℂ i.rep ^ 2 = 4 :=
  four_mass (rank e) (dimension_one h)

theorem exceptional : fusionFPDim ℂ (X).rep = 4 := by
  have q := (near h).quadratic
  rw [kappa h,ordinary_mass h] at q
  push_cast at q
  nlinarith [fusionFPDim_rep_pos ℂ (X)]

theorem total : fusionGlobalFPDim (C := C) ℂ = 20 := by
  rw [fusionGlobalFPDim_eq_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ (X)),
    ordinary_mass h,exceptional h]
  norm_num

theorem line_iff (i : I) : IsTensorInvertible i.rep ↔ i ≠ X := by
  constructor
  · rintro hi rfl
    have a := fusionFPDim_rep_of_invertible ℂ (X) hi
    rw [exceptional h] at a
    norm_num at a
  · intro hi
    exact tensorInvertible_of_fusionFPDim_sq ℂ i (by rw [dimension_one h i hi,one_pow])

theorem unitOrder : Nat.card (Skeleton C)ˣ = 4 := by
  rw [← pointed_order, Fintype.card_subtype]
  have eq : Finset.univ.filter (P).mem = Finset.univ.erase (X) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and,and_true]
    exact line_iff h i
  rw [eq,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,rank e]

omit [Fintype I] in
theorem square (Y : C) (hy : IsTensorInvertible Y) : Nonempty (Y ⊗ Y ≅ 𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := hy.simple
  obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of Y)
  let d : (e i).rep ≅ Y := eqToIso (congrArg SimpleClass.rep hi) ≪≫ SimpleClass.repOfIso _
  have f : e i = fusionDualClass ℂ (e i) := (laws.simple_labels ℂ e h).2 i
  let v := fusionDualClassRepIso ℂ (e i)
  let w : (e i).rep ≅ (e i).repᘁ := eqToIso (congrArg SimpleClass.rep f) ≪≫ v
  obtain ⟨_,_⟩ := (hy.of_iso d.symm).pairing_isIso ((e i).repᘁ : C)
  exact ⟨(d.symm ⊗ᵢ (d.symm ≪≫ w)) ≪≫ (asIso (η_ (e i).rep ((e i).repᘁ : C))).symm⟩

variable [Fintype (SimpleClass (Center C))]

theorem gram (i j : I) (hi : i ≠ X) :
    ∑ b : L, Restriction.coeff b i * Restriction.coeff b j =
      if j = X then 3 else if i = j then 5 else 1 := by
  obtain ⟨s,rfl⟩ := e.surjective i
  obtain ⟨t,rfl⟩ := e.surjective j
  apply (induction_gram_numbered e s t).trans
  simp only [h,e.injective.eq_iff]
  exact (by decide +kernel : ∀ s t, s ≠ 4 →
    (∑ l, ∑ k, (T) s l k * (T) l t k) = if t = 4 then 3 else if s = t then 5 else 1)
    s t (fun eq => hi (congrArg e eq))

end CatLib.RankFive.KleinTwenty
