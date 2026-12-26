/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:23:39 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Difference

/-! # Cancelling one factor of a relative product over super vector spaces -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {B D E : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

set_option maxHeartbeats 1200000 in
/-- Given extensions of a relative product and of its first factor, condense
the common diagonal to construct an extension of the other factor. -/
theorem Extends.cancel_left_aux (q : SuperWitt.Product D B E)
    (x : Extends E X) (y : Extends D Y) (p : Witt.Product X Y.reverse Z) :
    ∃ U, Extends B U ∧ classOf U = classOf X - classOf Y := by
  let := SimpleClass.fintype ℂ D.C
  let := SimpleClass.fintype ℂ B.C
  let := SimpleClass.fintype ℂ E.C
  obtain ⟨a, ha⟩ := x
  obtain ⟨b, hb⟩ := y
  let i := q.left.trans a
  let j := reversed (B := D) (Y := Y) b
  let m := q.right.trans a
  obtain ⟨A, hA, ⟨e⟩⟩ := connected_diagonal i j p
  refine ⟨Z.condense A.X hA, Extends.of_freeOn m p A.X hA ?_
    (block_induction_finrank i j p e) ?_, ?_⟩
  · intro V
    refine (block_central_of i j p (m.F.obj V) ?_).of_mono_right e.hom
    exact fun T => (a.centralizes _ _).mpr (q.centralizes T V).symm
  · have d := (fusionFPDim_iso ℂ e).trans (block_sum i j p)
    have dy : 2 * fusionGlobalFPDim (C := D.C) ℂ =
        fusionGlobalFPDim (C := Y.reverse.C) ℂ := (SuperWitt.isMinimalExtension_iff b).mp hb
    have pos := zero_lt_one.trans_le (one_le_fusionGlobalFPDim ℂ D.C)
    rw [d, ← dy, ← (SuperWitt.isMinimalExtension_iff a).mp ha]
    field_simp
    linarith [q.fpDim]
  · rw [sub_eq_add_neg, ← reverse_class]
    exact (condensation Z A.X hA).symm.trans p.add.symm

/-- On Witt classes, cancellation of a relative factor is subtraction of
the chosen extension of that factor. -/
theorem Extends.cancel_left (q : SuperWitt.Product D B E)
    (x : Extends E X) (y : Extends D Y) :
    ∃ U, Extends B U ∧ classOf U = classOf X - classOf Y :=
  x.cancel_left_aux q y (X.tensorProduct Y.reverse)

end CatLib.Fermionic
