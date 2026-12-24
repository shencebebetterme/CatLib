/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:40:51 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Ocneanu
public import CatLib.TensorCategory.DavydovYetter.Cocycles
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Primitives of multilinear natural cocycles

This is a formulation of rigidity using only the original cochain
equations. There is no resolution or choice of centralizer in the
statement.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MultitensorCategory k D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

open Multilinear

variable (A B : RelativeCenter F) (n : ℕ)
  {t : Family F (n+1) A.1 (𝟙_ D) B.1}

omit [IsAlgClosed k] [F.Additive] [F.Linear k] in
theorem primitive_of_isZero (p : HopfDouble.Relative F)
    (h : IsZero ((complex k p A B).homology (n+1)))
    (ht : Natural t) (hc : differential A B t = 0) :
    ∃ b : Family F n A.1 (𝟙_ D) B.1, Natural b ∧ differential A B b = t := by
  let c : cycles k p A B (n+1) :=
    ⟨⟨t, ht⟩, (mem_cycles k p A B (n+1) _).mpr hc⟩
  let := ModuleCat.subsingleton_of_isZero h
  have e : classOf k p A B (n+1) c = 0 := Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (CochainOf.succ_classOf_eq_zero (d k p A B) (square k p A B) n c).mp e
  exact ⟨b.val, b.property, (d_apply k p A B n b).symm.trans (congrArg Subtype.val hb)⟩

include k in
/-- Positive-degree Ocneanu rigidity in the original natural families. -/
theorem exists_primitive [CharZero k] (ht : Natural t) (hc : differential A B t = 0) :
    ∃ b : Family F n A.1 (𝟙_ D) B.1, Natural b ∧ differential A B b = t :=
  primitive_of_isZero k F A B n _ (ocneanu k F A B (Nat.succ_pos n)) ht hc

end CatLib.DavydovYetter.Bar
