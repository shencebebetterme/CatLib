/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:38:05 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenChoices
public import CatLib.FusionCategory.Braid.GeneratorComparison
import CatLib.FusionCategory.Frobenius.ModularPullback

/-! # The level-one boundary of the odd adjoint rule

At level one the generator is the tensor unit itself. The two channels
coalesce to a single vacuum channel. There is one braiding and one ribbon
choice on each tensor realization, both before and after taking classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- A rank-one fusion category has at most one braiding. -/
theorem subsingleton_braiding_of_rank_one (k : Type*) [Field k]
    {C : Type*} [Category* C] [FusionCategory k C] (rank : Nat.card (SimpleClass C) = 1) :
    Subsingleton (BraidedCategory C) := by
  let := (Nat.card_eq_one_iff_unique.mp rank).1
  have cover (i : SimpleClass C) :
      ∃ n, Nonempty (Retract i.rep (ActionLink.level (𝟙_ C) n)) := by
    rw [Subsingleton.elim i (fusionUnitClass k)]
    exact ⟨0,⟨Retract.ofIso (fusionUnitClassRepIso k)⟩⟩
  refine ⟨fun b c => braiding_ext_of_levels cover b c ?_⟩
  rw [@braiding_tensorUnit_left C _ _ b,@braiding_tensorUnit_left C _ _ c]

namespace SlTwo
open Tadpole SU2
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

section LevelOne
variable (e : Fin 1 ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable 1)
local notation "P" => evenModel 1 (1 : ℂ ≃ₐ[ℚ] ℂ)
include e

theorem even_one_unique_braiding : Subsingleton (BraidedCategory C) :=
  subsingleton_braiding_of_rank_one ℂ ((Nat.card_congr e.symm).trans (Nat.card_fin 1))

include h

theorem even_one_tensor_model : TensorCategory.IsTensorEquivalent ℂ C (P).C := by
  obtain ⟨B,c,f,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model ℂ C
  let a : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have g := (categoryTable_of_equivalence E e).trans h
  refine ((TensorCategory.isTensorEquivalent_iff ℂ C B).mpr ⟨E,m,a,l⟩).trans ?_
  apply (even_tensor_iff (ℓ := 1) (by decide) _ (P).labels g (P).table_eq).mpr
  exact (Alcove.loop_rank_one _).trans (Alcove.loop_rank_one _).symm

theorem even_one_braided_model [b : BraidedCategory C] :
    TensorCategory.IsBraidedEquivalent ℂ C (P).C := by
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C _).mp (even_one_tensor_model e h)
  have p := (even_one_unique_braiding e).elim (BraidingTransport.along E (P).braiding) b
  let : E.functor.Braided := { m with braided := (BraidingTransport.along_eq_iff E _ _).mp p }
  exact (TensorCategory.isBraidedEquivalent_iff ℂ C _).mpr ⟨E,inferInstance,a,l⟩

theorem even_one_nondegenerate [BraidedCategory C] : IsMugerNondegenerate C := by
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C _).mp (even_one_braided_model e h)
  exact Frobenius.nondegenerate_pullback ℂ E (evenModel_nondegenerate _ (by decide : 1%2 = 1))

theorem even_one_ribbon [BraidedCategory C] : Nonempty (RibbonStructure C) := by
  obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C _).mp (even_one_braided_model e h)
  exact ⟨(P).ribbon.pullback E.functor⟩

theorem even_one_fixed :
    Nat.card (BraidedCategory C) = 1 ∧ Nat.card (RibbonChoices C) = 1 := by
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C _).mp (even_one_tensor_model e h)
  obtain ⟨s,_⟩ := exists_ribbonChoices (P).ribbon E.functor
  let := even_unique_pivot (ℓ := 1) (by decide) e h
  have u := even_one_unique_braiding e
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨u,⟨s.1⟩⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨s⟩⟩⟩
  rintro ⟨b,r⟩ ⟨c,t⟩
  obtain rfl := u.elim b c
  let := b
  exact congrArg (Sigma.mk b) ((RibbonStructure.subsingleton_of_unique_pivot C).elim r t)

end LevelOne

variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (e : Fin (ℓ/2+1) ≃ SimpleClass C)
    (h : categoryTable ℂ e = evenTable ℓ)
include odd h

theorem even_fixed_counts : Nat.card (BraidedCategory C) = (if ℓ = 1 then 1 else 2) ∧
    Nat.card (RibbonChoices C) = (if ℓ = 1 then 1 else 2) := by
  split
  · subst ℓ
    exact even_one_fixed e h
  · exact ⟨even_card_braidings odd (by omega) e h, even_card_ribbonChoices odd (by omega) e h⟩

theorem even_odd_nondegenerate [BraidedCategory C] : IsMugerNondegenerate C := by
  by_cases a : ℓ = 1
  · subst ℓ
    exact even_one_nondegenerate e h
  exact even_nondegenerate odd (by omega) e h

theorem even_odd_ribbon [BraidedCategory C] : Nonempty (RibbonStructure C) := by
  by_cases a : ℓ = 1
  · subst ℓ
    exact even_one_ribbon e h
  exact ⟨(even_unique_ribbon odd (by omega) e h).exists.choose⟩

theorem even_odd_braiding_eq_of_equiv (b c : BraidedCategory C)
    (t : @TensorCategory.IsBraidedEquivalent ℂ _ C _ _ _ _ C _ _ _ _ b c) : b = c := by
  by_cases a : ℓ = 1
  · subst ℓ
    exact (even_one_unique_braiding e).elim b c
  exact (even_braided_equiv_iff_eq odd (by omega) e h b c).mp t

end SlTwo
end CatLib
