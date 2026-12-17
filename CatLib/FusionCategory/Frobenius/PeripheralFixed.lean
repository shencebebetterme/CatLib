/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:40:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PurePeripheral

/-! # Local fixed points without finite monodromy

The third pair twist is the inverse of the product of the first
two, up to the full twist. Its fixed point therefore follows from
the fixed point of the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open AffineTriangle

variable {I : Type*} {w : Fin 3 → I} {D : Type} [Nonempty D]

theorem fixed_one : Fixed (1 : Equiv.Perm D) := ⟨Classical.arbitrary _,rfl⟩

omit [Nonempty D] in
theorem fixed_square {X : Equiv.Perm D} (h : Fixed X) : Fixed (X^2) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,by rw [pow_two,Equiv.Perm.mul_apply,hv,hv]⟩

omit [Nonempty D] in
theorem fixed_conj {X : Equiv.Perm D} (h : Fixed X) (Y : Equiv.Perm D) :
    Fixed (Y*X*Y⁻¹) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨Y v,by rw [Equiv.Perm.mul_apply,show Y⁻¹ (Y v) = v from Y.symm_apply_apply _,
    Equiv.Perm.mul_apply,hv]⟩

theorem fixed_disks (t : GroupOn 3) {x y : stabilizer w}
    (hx : x.val = MulAut.conj t (a^2)) (hy : y.val = MulAut.conj t (b^2))
    (f : stabilizer w →* Equiv.Perm D) (z : f (total w) = 1)
    (u : Fixed (f x)) (v : Fixed (f y)) (p : Fixed (f (x*y))) :
    ∀ g ∈ twists (stabilizer w), Fixed (f g) := by
  intro g hg
  rcases disk_cases hg with e|e|⟨s,e⟩
  · rw [show g = 1 from Subtype.ext e,map_one]; exact fixed_one
  · rw [show g = total w from Subtype.ext e,z]; exact fixed_one
  obtain ⟨k,hk,d⟩ := pure_pair (t⁻¹*s)
  let σ := (MulAut.conj t).toMonoidHom
  have g' : g.val = σ ((t⁻¹*s)*a^2*(t⁻¹*s)⁻¹) := by
    rw [e]
    change s * a^2 * s⁻¹ = t * _ * t⁻¹
    group
  have pure : σ k ∈ (endpointPerm 3).ker :=
    (inferInstance : (endpointPerm 3).ker.Normal).conj_mem _
      (show k ∈ (endpointPerm 3).ker from hk) t
  let l : stabilizer w := ⟨σ k,pure_le_stabilizer w pure⟩
  have fix (m : stabilizer w) (eq : g.val = σ k * m.val * (σ k)⁻¹) (h : Fixed (f m)) :
      Fixed (f g) := by
    rw [show g = l*m*l⁻¹ from Subtype.ext eq,map_mul,map_mul,map_inv]
    exact fixed_conj h _
  change x.val = σ (a^2) at hx
  change y.val = σ (b^2) at hy
  rcases d with d|d|d
  · apply fix x _ u
    rw [g',d,map_mul,map_mul,map_inv,hx]
  · apply fix y _ v
    rw [g',d,map_mul,map_mul,map_inv,hy]
  have center : σ (fullTwist 3) = fullTwist 3 := by
    change t * fullTwist 3 * t⁻¹ = _
    rw [← (full_central t).eq,mul_inv_cancel_right]
  have third : b⁻¹*a^2*b = (a^2*b^2)⁻¹ * fullTwist 3 := by
    rw [← central_square]; simp only [pow_two]; group
  apply fix ((x*y)⁻¹*total w)
  · rw [g',d,third,map_mul,map_mul,map_inv,map_mul,center,map_inv,map_mul,
      Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_mul,hx,hy]
    rfl
  rw [map_mul,z,mul_one,map_inv]
  obtain ⟨r,hr⟩ := p
  exact ⟨r,by rw [← hr]; exact (f (x*y)).symm_apply_apply _ |>.trans hr.symm⟩

end CatLib.Frobenius.External.Three
