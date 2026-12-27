/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.Basic
/-
Finite semisimple categories of 1-morphisms at covered objects.
-/
public import CatLib.CategoryTheory.Bicategory.CoveredEquivalence
public import CatLib.CategoryTheory.Semisimple.NaturalRetract

@[expose] public section
/-!
# Semisimplicity at covered objects

Let the identity of an object of a locally linear bicategory be a summand of a sum of composites
through objects `a i`.  If the 1-morphisms into or out of the `a i` form finite semisimple
categories, then so do those into or out of the object.

* `CategoryTheory.Linear.IsFiniteSemisimple.of_naturalSum`: a category whose identity is a natural
  retract of a sum of functors through finite semisimple categories is finite semisimple.
* `CategoryTheory.Bicategory.isFiniteSemisimple_of_cover_left`,
  `CategoryTheory.Bicategory.isFiniteSemisimple_of_cover_right`: the 1-morphisms out of and into the
  object.
-/

universe t w v u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory

variable {k : Type t} [Field k]

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B] {I : Type*} [Fintype I] {x : B} {a : I → B}
  {f : ∀ i, x ⟶ a i} {g : ∀ i, a i ⟶ x} {s : ∀ i, 𝟙 x ⟶ f i ≫ g i} {r : ∀ i, f i ≫ g i ⟶ 𝟙 x}
  (h : ∑ i, s i ≫ r i = 𝟙 (𝟙 x))

include h

/-- The 1-morphisms out of a covered object form a finite semisimple category if those out of the
objects of the cover do. -/
theorem isFiniteSemisimple_of_cover_left {y : B} [HasFiniteBiproducts (x ⟶ y)]
    [IsIdempotentComplete (x ⟶ y)] (ha : ∀ i, Linear.IsFiniteSemisimple k (a i ⟶ y)) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  have : LocallyPreadditive B :=
    ⟨CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add, CatLib.TwoCategory.LocallyAdditive.add_whiskerRight⟩
  have {b c : B} (p : b ⟶ c) : (precomp y p).Additive := ⟨LocallyPreadditive.whiskerLeft_add p _ _⟩
  have {b c : B} (p : b ⟶ c) : (precomp y p).Linear k :=
    ⟨fun η c => CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul p c η⟩
  refine .of_naturalSum ha (fun i => precomp y (g i)) (fun i => precomp y (f i))
    (fun i => precompUnit (s i) y) (fun i => precompCounit (r i) y) fun u => ?_
  have h' := congr_app (sum_precompUnit h y) u
  rwa [NatTrans.app_sum] at h'

/-- The 1-morphisms into a covered object form a finite semisimple category if those into the
objects of the cover do. -/
theorem isFiniteSemisimple_of_cover_right {y : B} [HasFiniteBiproducts (y ⟶ x)]
    [IsIdempotentComplete (y ⟶ x)] (ha : ∀ i, Linear.IsFiniteSemisimple k (y ⟶ a i)) :
    Linear.IsFiniteSemisimple k (y ⟶ x) := by
  have : LocallyPreadditive B :=
    ⟨CatLib.TwoCategory.LocallyAdditive.whiskerLeft_add, CatLib.TwoCategory.LocallyAdditive.add_whiskerRight⟩
  have {b c : B} (p : b ⟶ c) : (postcomp y p).Additive :=
    ⟨LocallyPreadditive.add_whiskerRight _ _ p⟩
  have {b c : B} (p : b ⟶ c) : (postcomp y p).Linear k :=
    ⟨fun η c => CatLib.TwoCategory.LocallyLinear.smul_whiskerRight c η p⟩
  refine .of_naturalSum ha (fun i => postcomp y (f i)) (fun i => postcomp y (g i))
    (fun i => postcompUnit (s i) y) (fun i => postcompCounit (r i) y) fun u => ?_
  have h' := congr_app (sum_postcompUnit h y) u
  rwa [NatTrans.app_sum] at h'

end Bicategory

end CategoryTheory
