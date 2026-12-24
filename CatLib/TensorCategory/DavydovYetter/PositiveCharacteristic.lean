/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:44:26 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Semisimplicity
public import CatLib.TensorCategory.DavydovYetter.Primitive
public import CatLib.FusionCategory.Rigidity.NonzeroDimension
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Rigidity in arbitrary characteristic for nonzero dimension

GHS Remark 3.19 uses the global dimension of a fusion category.
The isomorphisms used to evaluate the paired dimensions need not
be natural or monoidal, and the sum is independent of their choice.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000



variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
  (hn : categoricalDimOfIso k s ≠ 0)
include hn

theorem ocneanu_of_dimension_ne_zero [MultitensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (A B : RelativeCenter F) {n : ℕ} (h : 0 < n) :
    IsZero ((complex k (centralizer k F) A B).homology n) := by
  let := (HasSplitCentralUnit.of_dimension_ne_zero s hn).split
  exact vanishing_of_split k F A B _ h

theorem multifusion_of_dimension_ne_zero [MultifusionCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] :
    IsMultifusionCategory k (RelativeCenter F) := by
  let := (HasSplitCentralUnit.of_dimension_ne_zero s hn).split
  exact multifusion_of_split k F

end CatLib.DavydovYetter.Bar
