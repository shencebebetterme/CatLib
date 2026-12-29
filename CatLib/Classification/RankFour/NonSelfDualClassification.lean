/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.NearGroupBound
public import CatLib.Classification.RankFour.DualPairFamilies
public import CatLib.Classification.RankFour.SFamilyClassification
public import CatLib.Models.RankFour.Membership

/-! # The six Table 1 rings with a non-self-dual simple

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, Theorem 4.8 (v2).
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Theorem 4.8 in the direction of exhaustion. For a rank-four complex
fusion category containing a non-self-dual simple, Table 1 has precisely
one representing row. It lies among the six rows listed here. -/
theorem classification_of_nonselfdual (rank : Fintype.card (SimpleClass C)=4)
    (nonself : ¬SelfDualSimples C) :
    ∃ m ∈ [Model.cyclicFour,.evenPartSPrime,.tambaraYamagamiC3,.repA4,.nearGroupC3Three,.nearGroupC3Six],
      m.Represents C ∧ ∀ l : Model, l.Represents C → l=m := by
  obtain ⟨p,hs⟩ := spherical_of_not_selfDualSimples rank nonself
  obtain ⟨e,hu,fixed|dual⟩ := category_number_duality ℂ rank
  · exfalso
    apply nonself
    intro i
    let := simple_rightDual ℂ i.rep
    obtain ⟨j,hj⟩ := e.surjective i
    have h : fusionDualClass ℂ i=i := hj ▸ fixed j
    exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans h.symm)
  · suffices found : ∃ m ∈ [Model.cyclicFour,.evenPartSPrime,.tambaraYamagamiC3,.repA4,.nearGroupC3Three,.nearGroupC3Six],
          categoryTable ℂ e=m.table by
      obtain ⟨m,mem,tab⟩ := found
      have rep := (m.represents_iff e).mpr (tab ▸ ⟨Equiv.refl _,fun _ _ _ => rfl⟩)
      exact ⟨m,mem,rep,fun l hl => (Model.unique_of_represents e rep).unique hl rep⟩
    rcases DualPairCover.two_families e hu dual p hs with ⟨m,tab⟩|⟨m,tab⟩
    · rcases nearGroup_parameter e hu dual m tab p hs with rfl|rfl|rfl|rfl
      · exact ⟨.tambaraYamagamiC3,by decide,tab⟩
      · exact ⟨.repA4,by decide,tab⟩
      · exact ⟨.nearGroupC3Three,by decide,tab⟩
      · exact ⟨.nearGroupC3Six,by decide,tab⟩
    · have bound := SFamily.parameter_le_one e hu dual p hs tab
      interval_cases m
      · exact ⟨.cyclicFour,by decide,tab⟩
      · exact ⟨.evenPartSPrime,by decide,tab⟩

end CatLib.RankFour
