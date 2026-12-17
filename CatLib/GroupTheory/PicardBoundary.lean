/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:47:39 +08:00
-/
module

public import CatLib.GroupTheory.PointedPicard

/-! # The boundary of the pointed Picard group -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
variable {G A : Type*} [CommGroup G] [CommGroup A] {q : quadraticForms G A}

/-- The inverse parameter is the transpose (Remark 5.13). -/
theorem shift_inv (g : fixed q) (χ ψ : G →* A) : χ (shift g⁻¹ ψ) = ψ (shift g χ) := by
  let z : G × (G →* A) := (1,χ)
  let w : G × (G →* A) := (1,ψ)
  have e : polar (double q) (g.val z) w = polar (double q) z (g.val.symm w) := by
    have t := g.property.1 (z * g.val.symm w)
    rw [map_mul,g.val.apply_symm_apply] at t
    rw [polar,polar,t,g.property.1,show double q (g.val.symm w) = double q w from
      (g⁻¹ : fixed q).property.1 w]
  rw [pairing,pairing] at e
  simp only [z,w,map_one,one_mul,mul_one,MonoidHom.one_apply] at e
  exact e.symm

/-- The negative copy in the double. -/
def negative (q : quadraticForms G A) : G →* G × (G →* A) :=
  (MonoidHom.id _).prod (bilinear q)⁻¹

theorem double_negative (q : quadraticForms G A) (x : G) :
    double q (negative q x) = (q.val x)⁻¹ := by
  change (bilinear q x x)⁻¹ * q.val x = _
  rw [bilinear_self,mul_inv,mul_assoc,inv_mul_cancel,mul_one]

def restrict (g : fixed q) : G →* G := MonoidHom.id _ / (shift g).comp (bilinear q)

theorem restrict_apply (g : fixed q) (x : G) :
    restrict g x = x / shift g (bilinear q x) := rfl

theorem on_negative (g : fixed q) (x : G) :
    g.val (negative q x) = negative q (restrict g x) := by
  change g.val (x,(bilinear q x)⁻¹) = (restrict g x,(bilinear q (restrict g x))⁻¹)
  rw [coordinates,restrict_apply,map_inv,map_div,map_inv]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]

theorem restrict_mul (g h : fixed q) (x : G) :
    restrict (g*h) x = restrict g (restrict h x) := by
  change (negative q (restrict (g*h) x)).1 = (negative q (restrict g (restrict h x))).1
  rw [← on_negative,← on_negative,← on_negative]
  rfl

theorem restrict_one (q : quadraticForms G A) (x : G) : restrict (1 : fixed q) x = x :=
  congrArg Prod.fst (on_negative (1 : fixed q) x).symm

theorem restrict_q (g : fixed q) (x : G) : q.val (restrict g x) = q.val x := by
  apply inv_injective
  rw [← double_negative,← double_negative,← on_negative,g.property.1]

/-- Restriction to the negative copy, equations (85) and (86). -/
def boundary (q : quadraticForms G A) : fixed q →* orthogonal q.val where
  toFun g :=
    ⟨{ toFun := restrict g
       invFun := restrict g⁻¹
       map_mul' := map_mul _
       left_inv x := by rw [← restrict_mul,inv_mul_cancel,restrict_one]
       right_inv x := by rw [← restrict_mul,mul_inv_cancel,restrict_one] },restrict_q g⟩
  map_one' := Subtype.ext (MulEquiv.ext (restrict_one q))
  map_mul' g h := Subtype.ext (MulEquiv.ext (restrict_mul g h))

theorem boundary_apply (g : fixed q) (x : G) :
    (boundary q g).val x = x / shift g (bilinear q x) := rfl

theorem fixes_radical (g : fixed q) (x : G) (hx : bilinear q x = 1) :
    (boundary q g).val x = x := by rw [boundary_apply,hx,map_one,div_one]

theorem ker_iff (g : fixed q) :
    g ∈ (boundary q).ker ↔ ∀ x, shift g (bilinear q x) = 1 := by
  constructor
  · intro h x
    have e : (boundary q g).val x = x := by rw [MonoidHom.mem_ker.mp h]; rfl
    rw [boundary_apply] at e
    exact (div_eq_self.mp e)
  · intro h
    exact Subtype.ext (MulEquiv.ext fun x => (boundary_apply g x).trans (by rw [h,div_one]; rfl))

theorem shift_radical (g : fixed q) (h : g ∈ (boundary q).ker) (χ : G →* A) :
    bilinear q (shift g χ) = 1 := by
  apply MonoidHom.ext
  intro x
  rw [symm,← shift_inv,(ker_iff _).mp ((boundary q).ker.inv_mem h),map_one]
  rfl

end CatLib.PointedPicard
