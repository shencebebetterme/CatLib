/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.SphericalUnit
public import CatLib.Classification.RankTwo.SphericalCover.Lifts
public import CatLib.Classification.RankTwo.Pivotal.SphericalDimension

/-! # The duality channel in rank two -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.RankTwo

open CatLib CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {δ : 𝟭 C ≅ doubleDual C ⋙ doubleDual C}

variable (hδ : FourthDualTensorCompatible δ) (s : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep))

section RankTwo

variable [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)
    (x : SimpleClass C) (hx : x ≠ fusionUnitClass ℂ)

include h in
/-- The duality channel on a self-dual simple is one-dimensional. -/
theorem duality_channel_dimension :
    Module.finrank ℂ ((fusionUnitClass (C := C) ℂ).rep ⟶ x.rep ⊗ x.rep) = 1 := by
  have hu := fusionMultiplicity_unit ℂ x x
  rw [dualClass_fixed ℂ h x, ite_eq_left rfl] at hu
  exact_mod_cast hu

include h hx in
/-- After normalizing the unit lift, a single nonzero vector in the one-dimensional
channel from the unit to X ⊗ X suffices for positivity of every unit channel. -/
theorem unitChannelsPositive_of_duality_channel
    (he : quantumDimension ℂ (s (fusionUnitClass ℂ)).1.hom = 1)
    (a : (fusionUnitClass ℂ).rep ⟶ x.rep ⊗ x.rep) (ha : a ≠ 0)
    (hc : a ≫ ((s x).tensor hδ (s x)).1.hom = (s (fusionUnitClass ℂ)).1.hom ≫ (doubleDual C).map a) :
    UnitChannelsPositive hδ s := by
  classical
  let e := fusionUnitClass (C := C) ℂ
  have hn (y : SimpleClass C) (hy : y ≠ e) : y = x := by
    have heq : (Finset.univ : Finset (SimpleClass C)) = {e, x} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ, h, Finset.card_pair (show e ≠ x from hx.symm)])).symm
    have hmem : y ∈ ({e,x} : Finset (SimpleClass C)) := heq ▸ Finset.mem_univ y
    simpa [hy] using hmem
  intro i j l hi u
  by_cases hij : i = e ∨ j = e
  · exact unit_factor_channels hδ s he _ _ _ hij u
  have hl : l = e := (or_iff_not_imp_left.mp ((or_assoc).mpr hi)) hij
  obtain ⟨hin, hjn⟩ := not_or.mp hij
  have hix := hn i hin
  have hjx := hn j hjn
  subst i j l
  obtain ⟨c, hcu⟩ := (finrank_eq_one_iff_of_nonzero' a ha).mp (duality_channel_dimension h x) u
  rw [← hcu, doubleDual_map_smul, Linear.smul_comp, Linear.comp_smul, hc]

include h hx in
/-- The rank-two descent criterion using only the duality channel and ENO divisibility
after choosing the normalized unit and a sign on X. -/
theorem spherical_of_duality_channel_and_quotient
    (he : quantumDimension ℂ (s (fusionUnitClass ℂ)).1.hom = 1)
    (a : (fusionUnitClass ℂ).rep ⟶ x.rep ⊗ x.rep) (ha : a ≠ 0)
    (hc : a ≫ ((s x).tensor hδ (s x)).1.hom = (s (fusionUnitClass ℂ)).1.hom ≫ (doubleDual C).map a) :
    let d := quantumDimension ℂ (s x).1.hom
    let u : ℂ := simpleDimension (fusionMultiplicity ℂ x.rep x.rep x.rep)
    IsIntegral ℤ ((1 + d ^ 2) / (1 + u ^ 2)) → AdmitsSphericalStructure C :=
  spherical_of_dimension_quotient hδ s (unitChannelsPositive_of_duality_channel hδ s h x hx he a ha hc) h x hx

include h hδ in
/-- In rank two, the fourth duality alone gives simple lifts with normalized unit. -/
theorem exists_simple_lifts_with_unit_dimension_one :
    ∃ s' : ∀ i : SimpleClass C, NormalizedLift i.rep (δ.app i.rep),
      quantumDimension ℂ (s' (fusionUnitClass ℂ)).1.hom = 1 := by
  choose v _ using fun i : SimpleClass C => two_normalized_lifts h i.rep (δ.app i.rep)
  obtain ⟨v', hv, _⟩ := exists_unit_normalized_lifts hδ v
  exact ⟨v', hv⟩
end RankTwo

end CatLib.RankTwo
