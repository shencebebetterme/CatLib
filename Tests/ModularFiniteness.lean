/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:05:33 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModularRank
import CatLib.FusionCategory.Finiteness.ModularBound

/-! # Clients of ribbon classification up to equivalence -/

open CategoryTheory CatLib
universe u

variable {I : Type*} {C : I → Type u} [∀ i, Category.{0} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) {n : ℕ} (e : ∀ i, Fin n ≃ SimpleClass (C i))

example {i j : I} (h : RibbonStructure.EquivalentOver ℂ (r i) (r j)) :
    ∃ F : LinearBraidedEquivalence ℂ (C j) (C i), ∀ X,
      F.equiv.functor.map ((r j).θ.hom.app X) = (r i).θ.hom.app (F.equiv.functor.obj X) :=
  h.symm

example (T : Finset I)
    (cover : ∀ i, ∃ j ∈ T, ∃ F : C j ≌ C i, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) := by
  obtain ⟨S,hS⟩ := RibbonStructure.finite_family_of_tensor_representatives ℂ r T cover
  exact RibbonStructure.finite_quotient_of_representatives ℂ r S hS

example (h : Finite (Quotient (RibbonStructure.familySetoid ℂ r))) :
    (Set.range fun i => categoryTable ℂ (e i)).Finite :=
  RibbonStructure.finite_tables_of_finite_quotient ℂ r e h

#print axioms finite_representatives_of_finite_range
#print axioms finite_representatives_of_finite_cover
#print axioms finite_quotient_iff_finite_representatives
#print axioms RibbonStructure.EquivalentOver.symm
#print axioms RibbonStructure.finite_family_of_tensor_representatives
#print axioms RibbonStructure.finite_tables_of_finite_quotient

example (h : (Set.range fun i => categoryTable ℂ (e i)).Finite) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  finite_ribbon_family_of_finite_tables ℂ e r h

example {D : ℝ} (h : ∀ i, fusionGlobalFPDim (C := C i) ℂ ≤ D) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) :=
  (finite_ribbon_quotient_iff_bounded_dimension ℂ r).mpr ⟨D,h⟩

include e in
example (hm : ∀ i, (r i).IsModular ℂ) (hw : ∀ i, IsWeaklyIntegralFusion (C := C i) ℂ) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver ℂ (r j) (r i) :=
  finite_weaklyIntegral_modular_family r hm e hw

example : Finite (Quotient ((ModularRankModel.ribbonSetoid.{u} n).comap
    (Subtype.val : ModularRankModel.WeaklyIntegral.{u} n → _))) :=
  ModularRankModel.finite_weaklyIntegral n

example (h : (rankSolutions n).Finite) :
    Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite_of_rankSolutions h

#print axioms finite_tensor_family_of_finite_tables
#print axioms finite_ribbon_family_of_finite_tables
#print axioms finite_ribbon_quotient_iff_finite_tables
#print axioms finite_tensor_family_of_bounded_dimension
#print axioms finite_ribbon_quotient_iff_bounded_dimension
#print axioms finite_weaklyIntegral_modular_family
#print axioms ModularRankModel.finite_weaklyIntegral
#print axioms ModularRankModel.finite_of_rankSolutions
#print axioms ModularRankModel.finite_iff_uniform_exponent
#print axioms ModularRankModel.finite_iff_finite_inverseDimension
