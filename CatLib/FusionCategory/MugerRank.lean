/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.MugerPrime
public import CatLib.FusionCategory.Dimension.MugerDecomposition

@[expose] public section

/-! # Ranks of modular subcategories -/

noncomputable section
namespace CatLib

open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] {r : RibbonStructure C}

/-- Müger factorization forces a composite rank whenever there is a
nontrivial proper nondegenerate subcategory. -/
theorem ClosedSimpleClasses.rank_factors_of_nondegenerate (S : ClosedSimpleClasses k C)
    (nd : IsMugerNondegenerate S.Category) (h₁ : S ≠ ClosedSimpleClasses.trivial k)
    (h₂ : S ≠ ⊤) :
    Nat.card (SimpleClass S.Category) * Nat.card (SimpleClass S.centralizer.Category) =
      Nat.card (SimpleClass C) ∧
    Nat.card (SimpleClass S.Category) < Nat.card (SimpleClass C) ∧
    Nat.card (SimpleClass S.centralizer.Category) < Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype k C
  have hc := S.centralizer_ne_top nd h₁
  exact ⟨S.rank_mul_centralizer_of_nondegenerate nd,
    S.rank_lt_of_ne_top h₂, S.centralizer.rank_lt_of_ne_top hc⟩

/-- Müger factorization forces a composite rank whenever there is a
nontrivial proper modular subcategory. -/
theorem ClosedSimpleClasses.rank_factors (S : ClosedSimpleClasses k C)
    (hs : (r.pullback S.property.ι).IsModular k) (h₁ : S ≠ ClosedSimpleClasses.trivial k)
    (h₂ : S ≠ ⊤) :
    Nat.card (SimpleClass S.Category) * Nat.card (SimpleClass S.centralizer.Category) =
      Nat.card (SimpleClass C) ∧
    Nat.card (SimpleClass S.Category) < Nat.card (SimpleClass C) ∧
    Nat.card (SimpleClass S.centralizer.Category) < Nat.card (SimpleClass C) := by
  let := SimpleClass.fintype k C
  let := BraidedFusionCategory.ofExisting k S.Category
  have nd := (r.pullback S.property.ι).isMugerNondegenerate_of_isModular k hs
  exact S.rank_factors_of_nondegenerate nd h₁ h₂

/-- In ranks at most five every nontrivial modular factorization has
two factors of rank two, and hence occurs in rank four. -/
theorem ClosedSimpleClasses.rank_factors_small (S : ClosedSimpleClasses k C)
    (hs : (r.pullback S.property.ι).IsModular k) (h₁ : S ≠ ClosedSimpleClasses.trivial k)
    (h₂ : S ≠ ⊤) (hi : Nat.card (SimpleClass C) ≤ 5) :
    Nat.card (SimpleClass S.Category) = 2 ∧
    Nat.card (SimpleClass S.centralizer.Category) = 2 ∧
    Nat.card (SimpleClass C) = 4 := by
  obtain ⟨e,lt,lt'⟩ := S.rank_factors hs h₁ h₂
  have up := lt.trans_le hi
  interval_cases Nat.card (SimpleClass S.Category) <;> omega

theorem RibbonStructure.IsModular.rank_four_of_nonprime (hm : r.IsModular k)
    (p : ¬ r.IsPrimeModular k) (hi : Nat.card (SimpleClass C) ≤ 5) :
    Nat.card (SimpleClass C) = 4 := by
  by_contra n
  apply p
  refine ⟨hm,fun S hs => ?_⟩
  by_contra! h
  exact n (S.rank_factors_small hs h.1 h.2 hi).2.2

/-- In a braided category of prime rank, every nondegenerate fusion
subcategory is trivial or the entire category. -/
theorem ClosedSimpleClasses.eq_trivial_or_top_of_prime_rank (S : ClosedSimpleClasses k C)
    (nd : IsMugerNondegenerate S.Category) (hp : Nat.Prime (Nat.card (SimpleClass C))) :
    S = ClosedSimpleClasses.trivial k ∨ S = ⊤ := by
  by_contra! h
  obtain ⟨e,lt,lt'⟩ := S.rank_factors_of_nondegenerate nd h.1 h.2
  rcases hp.dvd_mul.mp (dvd_of_eq e.symm) with ha | hb
  · exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_right (e.symm ▸ hp.pos)) ha) lt
  · exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (e.symm ▸ hp.pos)) hb) lt'

/-- A modular category of prime rank has no nontrivial proper modular
subcategory. The universes of objects, morphisms and scalars are independent. -/
theorem RibbonStructure.isPrimeModular_of_prime_rank (hm : r.IsModular k)
    (hp : Nat.Prime (Nat.card (SimpleClass C))) : r.IsPrimeModular k := by
  refine ⟨hm, fun S hs => ?_⟩
  let := SimpleClass.fintype k C
  let := BraidedFusionCategory.ofExisting k S.Category
  exact S.eq_trivial_or_top_of_prime_rank
    ((r.pullback S.property.ι).isMugerNondegenerate_of_isModular k hs) hp

end CatLib
