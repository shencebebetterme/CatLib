/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:15:49 +08:00
-/
import CatLib.TensorCategory.Module.MoritaTwoEquivalence

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite
open CatLib.DualModuleCategory

universe u
variable (k : Type*) [Field k] {C M : Type u} [Category.{u} C] [FiniteMultitensorCategory k C]
    [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (exactM : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ

include faithful in
example (R : Type u) [Category.{u} R] [Abelian R] [Linear k R] [FiniteAbelianCategory k R]
    [MonoidalLeftAction (DualModuleCategory C M k)ᴹᵒᵖ R]
    (h : IsExactModuleAction D R) :
    letI := reverseFiniteMultitensorOfExact k exactM
    LinearModuleCategory D R k →
    ∃ (N : Type u) (_ : Category.{u} N) (_ : Abelian N) (_ : Linear k N)
      (_ : MonoidalLeftAction C N), FiniteAbelianCategory k N ∧ LinearModuleCategory C N k ∧
      IsExactModuleAction C N ∧ Nonempty (ModuleEquivalence D R (RightExactModuleFunctor C M N k)) := by
  let := reverseFiniteMultitensorOfExact k exactM
  intro hR
  exact (moritaTwoEquivalence k exactM faithful).2.2 R h

#print axioms MoritaIntertwiner.lineator
#print axioms MoritaIntertwiner.comparisonLinear
#print axioms MoritaIntertwiner.comparisonEquivalence
#print axioms moritaPreimage
#print axioms moritaObjectEquivalence
#print axioms moritaEssentiallySurjective
#print axioms moritaTwoEquivalence
