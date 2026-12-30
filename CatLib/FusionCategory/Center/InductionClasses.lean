/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:22:47 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionImage

/-! # Induction on tensor autoequivalences up to monoidal isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
attribute [local instance] centerRigid
local notation "U" => Center.forget C

open BraidedAutEquivClass
variable (k) (P Q : C ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
    [Q.Monoidal] [Q.IsEquivalence] [Q.Additive] [Q.Linear k]

theorem induce_eq_iff : induce k P = induce k Q ↔
    MonoidallyIsomorphic ((U) ⋙ P) ((U) ⋙ Q) := by
  rw [induce,induce,of_eq_iff,isInduced_iff]
  exact ⟨(induction_forget P).symm.trans, (induction_forget P).trans⟩

theorem induce_eq_one_iff : induce k P = 1 ↔ MonoidallyIsomorphic (U) ((U) ⋙ P) := by
  rw [eq_comm]
  have h : MonoidallyIsomorphic (𝟭 (Center C) ⋙ (U)) (U) :=
    ⟨(U).leftUnitor, inferInstanceAs (NatTrans.IsMonoidal (U).leftUnitor.hom)⟩
  change of (LinearBraidedEquivalence.refl (k := k) (C := Center C)) =
    of (linearMapEquivalence P) ↔ _
  rw [of_eq_iff,isInduced_iff]
  exact ⟨h.symm.trans,h.trans⟩

end CatLib.FusionCenter
