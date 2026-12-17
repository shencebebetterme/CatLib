/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:29:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleSupport
public import CatLib.TensorCategory.Module.SerreSubcategory
public import CatLib.TensorCategory.Module.Reachability

/-! # Module subcategories supported on action orbits (EGNO 7.6.7)

A union of orbits determines a Serre class by requiring all simple
subquotients to lie in the selected set. A composition series and exactness
of each translation show that this class is stable under the action.
Projectivity then descends along the inclusion.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable {M : Type*} [Category* M] [Abelian M]

/-- The support criterion may be checked on any composition series. -/
theorem simpleSupportIn_iff_factors (k : Type*) [Field k] [Linear k M] [LocallyFinite k M]
    (S : Set (SimpleClass M)) {m : M} (s : ObjectCompositionSeries m) :
    simpleSupportIn S m ↔ ∀ i ∈ s.factors, i ∈ S := by
  simp only [simpleSupportIn, s.mem_factors_iff_isSubquotientOf k]

/-- A set of simple labels closed under reachability. In an exact module
category these are precisely the unions of orbits. -/
def IsActionStableSet (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    (S : Set (SimpleClass M)) : Prop :=
  ∀ ⦃i j⦄, i ∈ S → ActionReachable C i j → j ∈ S

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    {S : Set (SimpleClass M)}

/-- Stability of the supported subcategory implies closure of its labels. -/
theorem isActionStableSet_of_isModuleSubcategory (closed : IsModuleSubcategory C (simpleSupportIn S)) :
    IsActionStableSet C S := by
  rintro i j hi ⟨A, sub⟩
  exact closed A i.rep ((simpleSupportIn_rep_iff S i).mpr hi) j sub

variable [RigidCategory C]

variable (C) in
/-- The orbit through i is stable by transitivity. -/
theorem isActionStableSet_reachable (i : SimpleClass M) :
    IsActionStableSet C {j | ActionReachable C i j} :=
  fun _ _ ij jl => ActionReachable.trans ij jl

namespace IsActionStableSet

variable (k : Type*) [Field k] [Linear k M]

include k in
/-- Acting on an object supported on a stable set introduces no new labels
outside that set. A translate of a simple need not itself be simple. -/
theorem isModuleSubcategory [LocallyFinite k M] (hs : IsActionStableSet C S) :
    IsModuleSubcategory C (simpleSupportIn S) := by
  intro A m hm
  let F := actionLeft M A
  obtain ⟨hl, hr⟩ := actionLeft_exact (M := M) A
  let := F.additive_of_preserves_binary_products
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) m
  induction s with
  | zero z => exact (simpleSupportIn S).prop_of_isZero (F.map_isZero z)
  | snoc T ex simple _ ih =>
    obtain ⟨h₁, h₃⟩ := ((simpleSupportIn S).prop_iff_of_shortExact ex).mp hm
    refine (simpleSupportIn S).prop_X₂_of_shortExact (ex.map_of_exact F) (ih h₁) ?_
    let i := SimpleClass.of T.X₃
    let e : i.rep ≅ T.X₃ := SimpleClass.repOfIso T.X₃
    have hi : i ∈ S := (simpleSupportIn_rep_iff S i).mp ((simpleSupportIn S).prop_of_iso e.symm h₃)
    exact (simpleSupportIn S).prop_of_iso (F.mapIso e) (fun j h => hs hi ⟨A, h⟩)

/-- A union of orbits inherits the linear module category structure. -/
theorem linearModuleCategory [Abelian C] [Linear k C] [LinearModuleCategory C M k]
    (hs : IsActionStableSet C S) :
    letI := fullSubcategoryAction (simpleSupportIn S) (hs.isModuleSubcategory k)
    LinearModuleCategory C (simpleSupportIn S).FullSubcategory k :=
  (hs.isModuleSubcategory k).linearModuleCategory k

/-- EGNO 7.6.7, exactness of each supported module subcategory. -/
theorem isExactModuleAction [LocallyFinite k M] (hs : IsActionStableSet C S)
    (h : IsExactModuleAction C M) :
    letI := fullSubcategoryAction (simpleSupportIn S) (hs.isModuleSubcategory k)
    IsExactModuleAction C (simpleSupportIn S).FullSubcategory :=
  (hs.isModuleSubcategory k).isExactModuleAction h

end IsActionStableSet
end CatLib
