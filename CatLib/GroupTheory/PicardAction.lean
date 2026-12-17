/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:48:53 +08:00
-/
module

public import CatLib.GroupTheory.CrossedModule
public import CatLib.GroupTheory.PicardBoundary

/-! # The crossed module of the orthogonal stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
variable {G A : Type*} [CommGroup G] [CommGroup A] {q : quadraticForms G A}
set_option maxHeartbeats 500000

/-- Simultaneous change of degree and dual coordinates. -/
def lift (G A : Type*) [CommGroup G] [CommGroup A] :
    MulAut G →* MulAut (G × (G →* A)) where
  toFun g :=
    { toFun z := (g z.1,z.2.comp g.symm.toMonoidHom)
      invFun z := (g.symm z.1,z.2.comp g.toMonoidHom)
      left_inv z := Prod.ext (g.symm_apply_apply _) (MonoidHom.ext fun x =>
        congrArg z.2 (g.symm_apply_apply x))
      right_inv z := Prod.ext (g.apply_symm_apply _) (MonoidHom.ext fun x =>
        congrArg z.2 (g.apply_symm_apply x))
      map_mul' _ _ := Prod.ext (map_mul g _ _) (MonoidHom.ext fun _ => rfl) }
  map_one' := MulEquiv.ext fun _ => Prod.ext rfl (MonoidHom.ext fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext fun _ => Prod.ext rfl (MonoidHom.ext fun _ => rfl)

theorem lift_double (g : orthogonal q.val) (z : G × (G →* A)) :
    double q (lift G A g.val z) = double q z := by
  change z.2 (g.val.symm (g.val z.1)) * q.val (g.val z.1) = _
  rw [g.val.symm_apply_apply,g.property]
  rfl

def conjugate (g : orthogonal q.val) (m : fixed q) : fixed q := by
  refine ⟨lift G A g.val * m.val * lift G A (g⁻¹ : orthogonal q.val).val,?_,?_⟩
  · intro z
    exact (lift_double g _).trans ((m.property.1 _).trans (lift_double (g⁻¹ : orthogonal q.val) z))
  · intro x
    change lift G A g.val (m.val (g.val.symm x,1)) = _
    rw [m.property.2]
    exact Prod.ext (g.val.apply_symm_apply x) rfl

theorem conjugate_val (g : orthogonal q.val) (m : fixed q) :
    (conjugate g m).val = lift G A g.val * m.val * (lift G A g.val)⁻¹ :=
  congrArg (fun y => lift G A g.val * m.val * y) (map_inv (lift G A) g.val)

theorem conjugate_one (m : fixed q) : conjugate 1 m = m := by
  apply Subtype.ext
  rw [conjugate_val,Subgroup.coe_one,map_one,inv_one,one_mul,mul_one]

theorem conjugate_mul (g h : orthogonal q.val) (m : fixed q) :
    conjugate (g*h) m = conjugate g (conjugate h m) := by
  apply Subtype.ext
  simp only [conjugate_val,Subgroup.coe_mul,map_mul,mul_inv_rev,mul_assoc]

/-- Equation (59) for the double. -/
def action (q : quadraticForms G A) : orthogonal q.val →* MulAut (fixed q) where
  toFun g :=
    { toFun := conjugate g
      invFun := conjugate g⁻¹
      left_inv m := by rw [← conjugate_mul,inv_mul_cancel,conjugate_one]
      right_inv m := by rw [← conjugate_mul,mul_inv_cancel,conjugate_one]
      map_mul' m n := by
        apply Subtype.ext
        simp only [conjugate_val,Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left] }
  map_one' := MulEquiv.ext conjugate_one
  map_mul' g h := MulEquiv.ext (conjugate_mul g h)

/-- Equation (87). -/
theorem shift_action (g : orthogonal q.val) (m : fixed q) (χ : G →* A) :
    shift (action q g m) χ = g.val (shift m (χ.comp g.val.toMonoidHom)) := by
  change g.val (m.val (g.val.symm 1,χ.comp g.val.toMonoidHom)).1 = _
  rw [map_one]
  rfl

theorem equivariant (g : orthogonal q.val) (m : fixed q) :
    boundary q (action q g m) = g * boundary q m * g⁻¹ := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  have t : (bilinear q x).comp g.val.toMonoidHom = bilinear q (g.val.symm x) := by
    apply MonoidHom.ext
    intro y
    change polar q.val x (g.val y) = polar q.val (g.val.symm x) y
    have h := g.property (g.val.symm x * y)
    rw [map_mul,g.val.apply_symm_apply] at h
    rw [polar,polar,h,g.property,show q.val (g.val.symm x) = q.val x from (g⁻¹ : orthogonal q.val).property x]
  change _ = g.val ((boundary q m).val (g.val.symm x))
  rw [boundary_apply,boundary_apply,shift_action,t,map_div,g.val.apply_symm_apply]

theorem dual_boundary (m : fixed q) (χ : G →* A) :
    χ.comp (boundary q m).val.toMonoidHom = χ / bilinear q (shift m⁻¹ χ) := by
  apply MonoidHom.ext
  intro x
  change χ ((boundary q m).val x) = χ x / bilinear q (shift m⁻¹ χ) x
  rw [boundary_apply,map_div,symm,shift_inv]

theorem peiffer (m n : fixed q) : action q (boundary q m) n = m * n * m⁻¹ := by
  apply shift_injective
  apply MonoidHom.ext
  intro χ
  have t : shift m (χ / bilinear q (shift m⁻¹ χ)) * shift m⁻¹ χ = 1 := by
    have e := shift_mul m m⁻¹ χ
    rw [mul_inv_cancel] at e
    change (1 : G) = _ at e
    rw [map_div,← mul_div_right_comm]
    exact e.symm
  rw [shift_action,dual_boundary,boundary_apply,shift_mul (m*n),mul_div_right_comm,← map_div,
    shift_mul m n]
  rw [← mul_div_right_comm, mul_right_comm, t,one_mul]

/-- The pointed autoequivalence crossed module, including degenerate forms. -/
def crossedModule (q : quadraticForms G A) : CrossedModule (fixed q) (orthogonal q.val) where
  boundary := boundary q
  action := action q
  equivariant := equivariant
  peiffer := peiffer

end CatLib.PointedPicard
