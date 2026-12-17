/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:50:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MaskRelations

/-! # The subbraid on the strands selected by a mask -/

@[expose] public section
namespace CatLib.Frobenius.Disk.Mask
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n k : ℕ} (p : Mask n k)

private theorem run (g : GroupOn n) :
    ∃ x : GroupOn k, ∀ y, action n k g (p,y) = (p.act g,x*y) := by
  let K : Subgroup (GroupOn n) := {
    carrier := {t | ∀ j : Mask n k, ∃ x : GroupOn k, ∀ y, action n k t (j,y) = (j.act t,x*y)}
    one_mem' := fun j => ⟨1,fun y => by rw [map_one,one_mul,act_one]; rfl⟩
    mul_mem' := by
      intro a b ha hb j
      obtain ⟨x,hx⟩ := ha (j.act b)
      obtain ⟨z,hz⟩ := hb j
      exact ⟨x*z,fun y => by rw [map_mul,Equiv.Perm.mul_apply,hz,hx,act_mul,mul_assoc]⟩
    inv_mem' := by
      intro a ha j
      obtain ⟨x,hx⟩ := ha (j.act a⁻¹)
      refine ⟨x⁻¹,fun y => ?_⟩
      apply (action n k a).injective
      rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,hx,mul_inv_cancel_left,
        ← act_mul,mul_inv_cancel,act_one]
      rfl }
  have le : ⊤ ≤ K := by
    rw [← show Subgroup.closure (Set.range (generator n)) = ⊤ by
      rw [generator,PresentedGroup.closure_range_of]]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩ j
    refine ⟨j.move i,fun y => ?_⟩
    rw [action,lift_generator]
    change (j.act (strand n i),_) = _
    rw [strand,dite_eq_left (by omega)]
  exact le (Subgroup.mem_top g) p

def cut (g : GroupOn n) : GroupOn k := (action n k g (p,1)).2

theorem action_apply (g : GroupOn n) (y : GroupOn k) :
    action n k g (p,y) = (p.act g,p.cut g*y) := by
  obtain ⟨x,h⟩ := run p g
  rw [cut,h,h,mul_one]

theorem cut_mul (g h : GroupOn n) :
    p.cut (g*h) = (p.act h).cut g * p.cut h := by
  rw [cut,map_mul,Equiv.Perm.mul_apply,action_apply,action_apply,mul_one]

@[simp] theorem cut_one : p.cut 1 = 1 := by rw [cut,map_one]; rfl

theorem cut_inv (g : GroupOn n) : p.cut g⁻¹ = ((p.act g⁻¹).cut g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← cut_mul,mul_inv_cancel,cut_one]

theorem cut_conj {h : GroupOn n} (pure : endpointPerm n h = 1) (g : GroupOn n) :
    p.cut (g*h*g⁻¹) = (p.act g⁻¹).cut g * (p.act g⁻¹).cut h * ((p.act g⁻¹).cut g)⁻¹ := by
  rw [cut_mul,cut_mul,act_pure _ pure,cut_inv]

theorem cut_gen (i : Fin (n-1)) : p.cut (generator n i) = p.move i := by
  rw [cut,action,lift_generator]
  exact mul_one _

theorem cut_strand {i : ℕ} (hi : i+1 < n) : p.cut (strand n i) = p.move i := by
  rw [strand,dite_eq_left hi,cut_gen]

end CatLib.Frobenius.Disk.Mask
