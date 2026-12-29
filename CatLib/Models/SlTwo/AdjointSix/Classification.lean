/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:32:18 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Recognition
public import CatLib.Models.SlTwo.AdjointSix.Model

/-! # The three equivalence relations for the level-six even rule

The shifted loop classifies tensor, braided, and ribbon realizations.
For fixed labels a braided equivalence must also preserve the generator
twist. Interchanging the two non-invertible simples interchanges the
two possible twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix
open CategoryTheory MonoidalCategory FusionCenter Complex
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = rule)
    (f : Label ≃ SimpleClass D) (g : categoryTable ℂ f = rule)

include h

theorem tensor_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsTensorEquivalent ℂ C (model σ).C := by
  obtain ⟨σ,p⟩ := realized _ (quadratic e h)
  exact ⟨σ,(tensor_iff e h _ (model σ).table_eq).mpr p.symm⟩

theorem exists_braiding : Nonempty (BraidedCategory C) := by
  obtain ⟨σ,p⟩ := realized _ (quadratic e h)
  exact ⟨(pull e h _ (model σ).table_eq p.symm).choose⟩

section Braided
variable [BraidedCategory C]

theorem marked_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, Matches e (model σ).labels ∨ Matches e (swap.trans (model σ).labels) := by
  obtain ⟨σ,p⟩ := realized _ (quadratic e h)
  exact ⟨σ,alternatives e h _ (model σ).table_eq (model σ).ribbon
    (twist_separate σ) p.symm⟩

theorem braided_model :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsBraidedEquivalent ℂ C (model σ).C := by
  obtain ⟨σ,p⟩ := marked_model e h
  exact ⟨σ,p.elim (Matches.braided e _) (Matches.braided e _)⟩

theorem exists_ribbon : Nonempty (RibbonStructure C) := by
  obtain ⟨σ,p⟩ := marked_model e h
  exact p.elim (fun w => Matches.ribbon e _ w (model σ).ribbon)
      (fun w => Matches.ribbon e _ w (model σ).ribbon)

/-- Each of the two actual braidings supports exactly one ribbon. -/
@[instance_reducible] def uniqueRibbon : Unique (RibbonStructure C) := by
  have := pivot e h
  have := RibbonStructure.subsingleton_of_unique_pivot C
  exact uniqueOfSubsingleton (exists_ribbon e h).some

theorem twists (r : RibbonStructure C) :
    twistScalar ℂ r (e 0) = 1 ∧ twistScalar ℂ r (e 1) = -1 ∧
    twistScalar ℂ r (e 2) ^ 2 = -1 ∧ twistScalar ℂ r (e 3) = -twistScalar ℂ r (e 2) := by
  obtain ⟨σ,p|p⟩ := marked_model e h
  · have m := Matches.twist e h _ p r (model σ).ribbon
    rw [m,m,m,m,twist_zero,twist_one,twist_two,twist_three,← map_pow,I_sq,map_neg,map_one]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · have m := Matches.twist e h _ p r (model σ).ribbon
    rw [m,m,m,m,Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,Equiv.trans_apply,
      show swap 0 = 0 by decide,show swap 1 = 1 by decide,show swap 2 = 3 by decide,
      show swap 3 = 2 by decide,twist_zero,twist_one,twist_two,twist_three,
      neg_sq,← map_pow,I_sq,map_neg,map_one,neg_neg]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem distinct_twists (r : RibbonStructure C) :
    twistScalar ℂ r (e 2) ≠ twistScalar ℂ r (e 3) := by
  obtain ⟨_,_,p,q⟩ := twists e h r
  rw [q]
  intro a
  have z : twistScalar ℂ r (e 2) = 0 := by linear_combination a / 2
  rw [z] at p
  norm_num at p

variable [BraidedCategory D]
include g

theorem braided_iff : TensorCategory.IsBraidedEquivalent ℂ C D ↔
    parameter e h = parameter f g := by
  refine ⟨fun p => (tensor_iff e h f g).mp p.isTensorEquivalent,?_⟩
  let s := (uniqueRibbon f g).default
  intro a
  exact (alternatives e h f g s (distinct_twists f g s) a).elim
    (Matches.braided e _) (Matches.braided e _)

theorem ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔ parameter e h = parameter f g := by
  have := pivot e h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (braided_iff e h f g)

theorem marked_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    Matches e f ↔ parameter e h = parameter f g ∧
      twistScalar ℂ r (e 2) = twistScalar ℂ s (f 2) :=
  matches_iff e h f g r s (distinct_twists f g s)

end Braided

theorem ribbon_model [BraidedCategory C] (r : RibbonStructure C) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.IsRibbonEquivalent ℂ r.θ (model σ).ribbon.θ := by
  obtain ⟨σ,p⟩ := realized _ (quadratic e h)
  exact ⟨σ,(ribbon_iff e h _ (model σ).table_eq r (model σ).ribbon).mpr p.symm⟩

end CatLib.RankFour.AdjointSix
