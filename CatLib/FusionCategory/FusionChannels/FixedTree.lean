/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:24:33 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.LineTrees

/-! # Associativity from fixed recoupling coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.FusionChannels
open CategoryTheory
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)
    (A : N.Recoupling k) (a : I) (x : N.allows a a a) (u : N.allows a a N.unit)
include x u

theorem scalar_of_fixed (h : ∀ i, A.F a a a N.unit i a = if i=a then 1 else 0) :
    N.leftLineProj a a a N.unit a = assocHom A _ _ _ ≫ N.rightLineProj a a a N.unit a := by
  apply N.lineTriple_ext
  intro i
  rw [N.leftLineProj_apply _ _ _ _ _ _ x u,component_comp,
    N.rightLineProj_assoc _ _ _ _ _ _ _ x u,h]
  split <;> simp

theorem vector_of_fixed (s : k)
    (h : ∀ i, s * A.F a a a a i N.unit + A.F a a a a i a =
      (if i=N.unit then s else 0) + (if i=a then 1 else 0)) :
    s • N.leftLineProj a a a a N.unit + N.leftLineProj a a a a a =
      assocHom A _ _ _ ≫ (s • N.rightLineProj a a a a N.unit + N.rightLineProj a a a a a) := by
  have l : N.allows N.unit a a := by simp [N.unit_left]
  have r : N.allows a N.unit a := by simp [N.unit_right]
  apply N.lineTriple_ext
  intro i
  rw [component_add_apply,component_smul_apply,
    N.leftLineProj_apply _ _ _ _ _ _ u l,N.leftLineProj_apply _ _ _ _ _ _ x x,
    component_comp,component_add_apply,component_smul_apply,
    N.rightLineProj_assoc _ _ _ _ _ _ _ u r,N.rightLineProj_assoc _ _ _ _ _ _ _ x x,
    smul_smul,← add_smul,h]
  split_ifs <;> simp [add_smul]

end CatLib.FusionChannels
