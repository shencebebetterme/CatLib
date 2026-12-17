/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:44:50 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFour
public import CatLib.Models.Ising.TambaraYamagami
public import CatLib.Models.TambaraYamagami.OrderTwo

/-! # The two Ising tensor categories in dimension four (EGNO 9.14.9)

The rank-three multiplication table numbers the objects as unit, spin and
fermion. Relabeling gives the self-duality fusion rules for the group of
order two. The Tambara–Yamagami classification then recovers the tensor
equivalence, including the sign of the associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory TambaraYamagami
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private def spinLabels : Fin 3 ≃ Label (ZMod 2) :=
  (Equiv.swap 1 2).trans Ising.tambaraYamagamiLabels

private theorem spinTable : ∀ a b c : Fin 3, RankThree.table .ising a b c =
    fusion (spinLabels a) (spinLabels b) (spinLabels c) := by decide +kernel

/-- Every nonpointed complex fusion category of dimension four is linearly
tensor equivalent to one of the two Ising tensor categories. -/
theorem isingEquivalence_of_four_nonpointed (dim : fusionGlobalFPDim (C := C) ℂ = 4)
    (nonpointed : ¬ IsPointedTensorCategory (C := C)) :
    ∃ (ε : ℤˣ) (E : C ≌ TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)),
      Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ := by
  obtain ⟨Q⟩ := isingBasedRing_of_four_nonpointed dim nonpointed
  obtain ⟨n,_,table⟩ := RankThree.model_numbering Q
  let e := spinLabels.symm.trans n
  have h (a b c : Label (ZMod 2)) :
      fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep = fusion a b c := by
    change categoryTable ℂ n (spinLabels.symm a) (spinLabels.symm b) (spinLabels.symm c) = _
    rw [table,spinTable,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  obtain ⟨χ,τ,params,E,mono,lin⟩ := TambaraYamagami.classification ℂ e h
  obtain rfl := eq_cyclicBicharacter_two χ
  obtain ⟨ε,rfl⟩ := eq_cyclicTau_two (cyclicBicharacter 2) τ
  exact ⟨ε,E,mono,lin⟩

/-- EGNO 9.14.9 over ℂ, giving actual linear monoidal equivalences. -/
theorem prime_square_classification {p : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (ε : ℤˣ) (E : C ≌ TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear ℂ) := by
  by_cases pointed : IsPointedTensorCategory (C := C)
  · exact Or.inl pointed
  · rcases hp.eq_two_or_odd' with two | odd
    · refine Or.inr ⟨two,isingEquivalence_of_four_nonpointed ?_ pointed⟩
      norm_num [two] at dim
      exact dim
    · exact (pointed (pointed_of_odd_prime_square hp dim odd)).elim

end CatLib.FusionGrading

