/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:07:07 +08:00
-/
module

public import CatLib.Classification.RankTwo.FibonacciRule
public import CatLib.FusionCategory.Grading.DisjointAdjoint

/-! # Centralization by a disjoint Fibonacci factor

In either tensor form, every simple occurs in its own square and is
self-dual. Hence the adjoint subcategory is the entire factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses ℂ C}

/-- A Fibonacci factor coincides with its adjoint. -/
theorem adjoint_fibonacci (N : Fibonacci.Numbering S.Category) : S.adjoint = S := by
  refine le_antisymm S.adjoint_le_self ((property_le_iff ..).mp ?_)
  rw [property_adjoint,show S.property = simpleSupport S.mem from rfl,
    adjointSubcategory_support ℂ]
  intro X hx i hi
  have a : S.mem i := hx i hi
  refine .of_mem ⟨i,a,?_⟩
  obtain ⟨j,hj⟩ := (N.label.trans S.simpleEquiv).surjective ⟨i,a⟩
  have u : (S.simpleEquiv (N.label 0)).val = fusionUnitClass ℂ := by
    rw [N.unit,S.unit_label]
  have e : (S.simpleEquiv (N.label j)).val = i := congrArg Subtype.val hj
  have m (l) (h : l = 0 ∨ l = j) :
      fusionMultiplicity ℂ i.rep i.rep (S.simpleEquiv (N.label l)).val.rep = 1 := by
    have p : categoryTable ℂ N.label j j l = 1 := by
      rw [N.table]
      exact (by decide : ∀ a b, b = 0 ∨ b = a → RankTwo.table 1 a a b = 1) j l h
    unfold categoryTable at p
    rwa [S.multiplicity,e] at p
  have dual : fusionDualClass ℂ i = i := by
    have p := fusionMultiplicity_unit ℂ i i
    rw [← u,m 0 (.inl rfl)] at p
    split at p
    · exact Eq.symm ‹_›
    · norm_num at p
  rw [fusion_coeff_ne_zero_iff]
  change ∃ f : i.rep ⟶ i.rep ⊗ (fusionDualClass ℂ i).rep, f ≠ 0
  rw [dual]
  have t := m j (.inr rfl)
  rw [e] at t
  have pos : 0 < fusionMultiplicity ℂ i.rep i.rep i.rep := t.symm ▸ Nat.one_pos
  exact Module.finrank_pos_iff_exists_ne_zero.mp pos

/-- No modularity, pivotal structure, or positivity assumption is needed. -/
theorem disjoint_fibonacci (N : Fibonacci.Numbering S.Category)
    (d : ∀ i, S.mem i → T.mem i → i = fusionUnitClass ℂ) : S ≤ T.centralizer := by
  rw [le_centralizer_iff]
  have p := T.disjoint_adjoint S (fun i a b => d i b a)
  rwa [adjoint_fibonacci N] at p

end CatLib.ClosedSimpleClasses
