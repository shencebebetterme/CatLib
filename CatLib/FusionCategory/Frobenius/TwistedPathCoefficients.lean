/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:52:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwistMatrices

/-! # Coefficients of a twisted associator and its inverse -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Tree
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Cable
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {P : N.RigidForm ℂ}

variable (P : N.RigidForm ℂ) (a b c d : I)
    (x y : FusionMultiplicity.Path I M)

theorem on_left :
    component (α_ (P.line a) (P.line b) (P.line c)).hom d (N.leftPath a b c d x) =
      ∑ y, P.data.F a b c d x y • N.rightPath a b c d y := by
  obtain ⟨p,i,j⟩ := x
  exact Rules.assocHom_pure P.data _ _ _ _ _ _ _ _ _ _ _ _ _

theorem on_right :
    component (α_ (P.line a) (P.line b) (P.line c)).inv d (N.rightPath a b c d y) =
      ∑ x, P.data.G a b c d x y • N.leftPath a b c d x := by
  obtain ⟨p,i,j⟩ := y
  exact Rules.assocInv_pure P.data _ _ _ _ _ _ _ _ _ _ _ _ _

theorem forward_entry :
    N.readRight a b c d y (component (α_ (P.line a) (P.line b) (P.line c)).hom d
      (N.leftPath a b c d x)) = P.data.F a b c d x y := by
  rw [on_left]
  simp only [map_sum,map_smul,readRight_path,smul_eq_mul,ite_and,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split
  · rfl
  rename_i h
  exact (not_ne_iff.mp fun e => h (P.data.supportF _ _ _ _ _ _ e).2).symm

theorem reverse_entry :
    N.readLeft a b c d x (component (α_ (P.line a) (P.line b) (P.line c)).inv d
      (N.rightPath a b c d y)) = P.data.G a b c d x y := by
  rw [on_right]
  simp only [map_sum,map_smul,readLeft_path,smul_eq_mul,ite_and,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split
  · rfl
  rename_i h
  exact (not_ne_iff.mp fun e => h (P.data.supportG _ _ _ _ _ _ e).1).symm

variable (T : End (source P a b c))

theorem forward_twisted :
    N.readRight a b c d y (component
      (T.asHom ≫ (α_ (P.line a) (P.line b) (P.line c)).hom) d (N.leftPath a b c d x)) =
      (padded P a b c d T * forward P.data a b c d) x y := by
  rw [component_comp,padded_expand P a b c d T x,Matrix.mul_apply]
  simp only [map_sum,map_smul,smul_eq_mul,forward_entry]
  rfl

theorem reverse_rows :
    N.readLeft a b c d x (component
      ((α_ (P.line a) (P.line b) (P.line c)).inv ≫ T.asHom) d (N.rightPath a b c d y)) =
      (reverse P.data a b c d * rows P a b c d T) y x := by
  rw [component_comp,on_right,Matrix.mul_apply]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

theorem reverse_mask :
    reverse P.data a b c d * rows P a b c d 1 = reverse P.data a b c d := by
  ext y x
  rw [← reverse_rows,End.one_asHom,Category.comp_id,reverse_entry]
  rfl

theorem reverse_twisted :
    N.readLeft a b c d x (component
      ((α_ (P.line a) (P.line b) (P.line c)).inv ≫ T.asHom) d (N.rightPath a b c d y)) =
      (reverse P.data a b c d * padded P a b c d T) y x := by
  rw [padded,mul_sub,mul_add,mul_one,reverse_mask,add_comm,add_sub_cancel_right,reverse_rows]

end Tree


end CatLib.Frobenius.Growth
