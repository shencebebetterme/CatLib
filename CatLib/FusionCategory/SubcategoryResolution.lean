/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:13:31 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector

/-! # Resolving the identity by the simple labels of a fusion subcategory -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)]

/-- The simple labels of S, represented in the ambient category. -/
abbrev Label := {i : SimpleClass C // S.mem i}

/-- The representative considered as an object of the full subcategory. -/
def labelObject (i : S.Label) : S.Category := ⟨i.val.rep, (S.simple_rep i.val).mpr i.property⟩

/-- Duality permutes the simple labels of S. -/
def dualLabel : S.Label ≃ S.Label where
  toFun i := ⟨fusionDualClass k i.val, S.dual _ i.property⟩
  invFun i := ⟨fusionDualClass k i.val, S.dual _ i.property⟩
  left_inv _ := Subtype.ext (fusionDualClass_involutive k _)
  right_inv _ := Subtype.ext (fusionDualClass_involutive k _)

/-- Sum only the projectors indexed by the subcategory: these exhaust a supported object. -/
theorem sum_labelProjector {Z : C} (hZ : S.property Z) :
    ∑ i : S.Label, (simpleSupportProjector k (· = i.val)).app Z = 𝟙 Z := by
  apply FusionCenter.hom_ext_from_simple k
  intro a f
  change a.rep ⟶ Z at f
  by_cases hf : f = 0
  · simp [hf]
  let j : S.Label := ⟨a, hZ a ⟨f,hf⟩⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · exact ((comp_simpleSupportProjector (k := k) (· = j.val) a f).trans
      (ite_eq_left (show a = j.val from rfl))).trans (Category.comp_id f).symm
  · intro b _ hb
    have h : a ≠ b.val := fun he => hb (Subtype.ext he.symm)
    exact (comp_simpleSupportProjector (k := k) (· = b.val) a f).trans (ite_eq_right h)
  · simp

theorem sum_dualLabelProjector {Z : C} (hZ : S.property Z) :
    ∑ i : S.Label, (simpleSupportProjector k (· = fusionDualClass k i.val)).app Z = 𝟙 Z := by
  exact ((S.dualLabel).sum_comp (fun j => (simpleSupportProjector k (· = j.val)).app Z)).trans
    (S.sum_labelProjector hZ)

end CatLib.ClosedSimpleClasses
