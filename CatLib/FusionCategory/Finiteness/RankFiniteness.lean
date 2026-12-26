/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:51:43 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.BoundedModularRank
public import CatLib.NumberTheory.UnitEquationFiniteness

/-!
# Rank-finiteness for complex modular categories

All complex modular categories of a given rank form a finite set of
linear ribbon equivalence classes. The arithmetic input is the proved
unit equation theorem in the single number field fixed by the rank.
The categorical part uses Ocneanu finiteness for arbitrary multiplicities
and transport of braidings and twists. The numbering of simples is forgotten.

The family version permits varying ranks up to a common bound. Neither
weak integrality nor pseudo-unitarity is assumed.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
Theorems 3.1 and 3.19, and Etingof, Nikshych and Ostrik, *On fusion categories*,
Theorem 2.28.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
universe u v w

/-- The normalized dimension rows are drawn from a finite set for every rank. -/
theorem rankSolutions_finite (n : ℕ) : (rankSolutions n).Finite :=
  (finite_properUnitSolutions (rankUnits n) (rankUnits_fg n) (Fin n)).subset fun _ h => h.1

/-- **Modular rank-finiteness.** The quotient of all complex modular
categories of rank `n` by linear braided equivalences preserving the twist
is finite. The object universe is arbitrary. -/
theorem ModularRankModel.finite (n : ℕ) :
    Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite_of_rankSolutions (rankSolutions_finite n)

/-- A rank bound alone gives a common denominator exponent for the inverse
global dimension, in the cyclotomic field determined by that rank. -/
theorem ModularRankModel.uniform_exponent (n : ℕ) :
    ∃ m : ℕ, ∀ X : ModularRankModel.{u} n,
      IsIntegral ℤ ((rankConductor n : ℂ)^m * X.inverseDimension) :=
  (ModularRankModel.finite_iff_uniform_exponent n).mp (ModularRankModel.finite n)

variable {N : ℕ}

/-- The bound on global FP dimension uses no restriction on the Hom universe. -/
theorem modular_globalFPDim_le_of_rank_le {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    [BraidedCategory C] (r : RibbonStructure C) (hm : r.IsModular ℂ)
    (hr : Nat.card (SimpleClass C) ≤ N) :
    fusionGlobalFPDim (C := C) ℂ ≤ modularFPDimBound N :=
  modular_globalFPDim_le_of_bounded_rows r hm hr fun n _ => rankSolutions_finite n

/-- In any modular family of bounded rank, only finitely many global
FP dimensions occur, independently of the object and morphism universes. -/
theorem finite_modular_dimensions_of_rank_le {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N) :
    (Set.range fun i => fusionGlobalFPDim (C := C i) ℂ).Finite :=
  finite_modular_dimensions_of_bounded_rows r hm hr fun n _ => rankSolutions_finite n

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) (hm : ∀ i, (r i).IsModular ℂ)
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ N)

include hm hr

/-- Any family of complex modular categories of ranks at most `N` has a
finite quotient by linear ribbon equivalence. -/
theorem finite_modular_quotient_of_rank_le :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  finite_modular_quotient_of_bounded_rows r hm hr fun n _ => rankSolutions_finite n

/-- A finite set of representatives can be selected inside the original
family, with a ribbon equivalence from each representative to its members. -/
theorem finite_modular_family_of_rank_le :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  finite_modular_family_of_bounded_rows r hm hr fun n _ => rankSolutions_finite n

end CatLib
