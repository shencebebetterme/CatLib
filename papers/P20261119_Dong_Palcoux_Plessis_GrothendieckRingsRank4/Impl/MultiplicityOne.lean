/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Models.RankFour.Membership
public import CatLib.Classification.RankFour.MultiplicityOneTables
public import CatLib.Classification.RankFour.NearGroupThreeDNumber

/-! # Classification of multiplicity-free rank-four Grothendieck rings -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every multiplicity-free rank-four complex fusion category has the
based Grothendieck ring of a unique row of Table 1. -/
theorem classification_of_multiplicity_one (rank : Fintype.card (SimpleClass C) = 4)
    (one : ∀ i j k : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep k.rep ≤ 1) :
    ∃! m : Model, m.Represents C := by
  obtain ⟨e, _, forms⟩ := category_census ℂ rank
  let cut (a : ℕ) (h : a ≤ 1) : Fin 2 := ⟨a, by omega⟩
  have bound (i j k : Fin 4) : categoryTable ℂ e i j k ≤ 1 := one (e i) (e j) (e k)
  suffices found : ∃ m : Model, m.table.Isomorphic (categoryTable ℂ e) by
    obtain ⟨m, hm⟩ := found
    exact Model.unique_of_represents e ((m.represents_iff e).mpr hm)
  rcases forms with ⟨a,b,c,d,u,f,g,h,i,j,table,eqs⟩ | ⟨a,b,c,d,u,f,table,eqs⟩
  · rw [table] at bound ⊢
    exact selfDual_binary_tables
      (cut a (bound 1 1 1)) (cut b (bound 1 1 2)) (cut c (bound 1 1 3))
      (cut d (bound 1 2 2)) (cut u (bound 1 2 3)) (cut f (bound 1 3 3))
      (cut g (bound 2 2 2)) (cut h (bound 2 2 3)) (cut i (bound 2 3 3))
      (cut j (bound 3 3 3)) eqs
  · rw [table] at bound ⊢
    rcases dualPair_binary_tables
      (cut a (bound 1 1 1)) (cut b (bound 1 1 2)) (cut c (bound 1 2 2))
      (cut d (bound 1 2 3)) (cut u (bound 2 2 2)) (cut f (bound 2 2 3)) eqs with found | extra
    · exact found
    · have := nearGroup_three_dvd e 1 (table.trans extra)
      omega

end Papers.Rank4
