/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:35:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.GrothendieckAction
public import CatLib.TensorCategory.Module.Indecomposable
public import CatLib.TensorCategory.Module.Separated

/-! # Irreducibility of the Grothendieck module (EGNO 7.7.2)

A proper invariant subset of the simple basis and its complement are
both stable. Their supported subcategories would split the module
category as a nontrivial direct sum.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped CatLib.AbelianProduct CatLib.ModuleDirectSum CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Category* M]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [EnoughProjectives C] (h : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M)

include h hi

/-- In an indecomposable exact module category a nonempty union of orbits
must contain all simple classes. -/
theorem IsIndecomposableModuleCategory.stableSet_eq_univ
    {S : Set (SimpleClass M)} (hs : IsActionStableSet C S) (hne : S.Nonempty) :
    S = Set.univ := by
  let A := simpleSupportIn S
  let B := simpleSupportIn Sᶜ
  have ht := hs.compl k h
  let := fullSubcategoryAction A (hs.isModuleSubcategory k)
  let := fullSubcategoryAction B (ht.isModuleSubcategory k)
  let := hs.linearModuleCategory k
  let := ht.linearModuleCategory k
  obtain ⟨e, _, _⟩ := ModuleDirectSum.exists_separatedEquivalence k
    (hs.isModuleSubcategory k) (ht.isModuleSubcategory k)
    (simpleSupportIn_disjoint k disjoint_compl_right) (hs.split k h)
  rcases hi A.FullSubcategory B.FullSubcategory e with za | zb
  · obtain ⟨i, si⟩ := hne
    let X : A.FullSubcategory := ⟨i.rep, (simpleSupportIn_rep_iff S i).mpr si⟩
    exact (Simple.not_isZero i.rep (A.ι.map_isZero (za X))).elim
  · apply Set.eq_univ_of_forall
    intro i
    by_contra si
    let Y : B.FullSubcategory := ⟨i.rep, (simpleSupportIn_rep_iff Sᶜ i).mpr si⟩
    exact Simple.not_isZero i.rep (B.ι.map_isZero (zb Y))

/-- There is only one orbit whenever a simple object exists. -/
theorem IsIndecomposableModuleCategory.reachable (i j : SimpleClass M) :
    ActionReachable C i j := by
  have all := hi.stableSet_eq_univ k h (isActionStableSet_reachable C i)
    ⟨i, ActionReachable.refl i⟩
  exact show j ∈ {l | ActionReachable C i l} from all.symm ▸ Set.mem_univ j

/-- EGNO Proposition 7.7.2, with composition multiplicities in the actual
Grothendieck group of the module category. -/
theorem IsIndecomposableModuleCategory.irreducible
    [MonoidalPreadditive C] [IsMultitensorCategory k C] :
    letI := LinearModuleCategory.grothendieckModule k C M
    (LinearModuleCategory.positiveModuleBasis k C M).IsIrreducible :=
  LinearModuleCategory.irreducible_of_reachable k (hi.reachable k h)

end CatLib
