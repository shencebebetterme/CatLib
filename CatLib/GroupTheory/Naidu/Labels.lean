/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:54:05 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.CrossedProduct

/-! # Character labels for a bitransitive pointed bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.Naidu
open scoped Classical
set_option maxHeartbeats 800000
variable {G B K A : Type*} [Group G] [Group B] [Group K] [CommGroup A]
  {π : G →* K} {q : B →* K} {ω : G → G → G → A} {θ : B → B → B → A}
set_option backward.isDefEq.respectTransparency false

namespace Data
variable (t : Data π q ω θ) (u : Section π) (s : Section q)

theorem gamma_ker_mul (b : B) (c : q.ker) (h : π.ker) :
    t.γ (b*c.val) 1 h.val = t.γ b 1 h.val * t.γ c.val 1 h.val := by
  have e := t.productLaw b c.val 1 h.val
  rw [show q c.val = 1 from c.property,show π h.val = 1 from h.property,
    mul_one,div_self',div_eq_one] at e
  exact e.symm

theorem gamma_one (h : π.ker) : t.γ 1 1 h.val = 1 := by
  have e := t.gamma_ker_mul 1 1 h
  rw [Subgroup.coe_one,one_mul] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

/-- The pairing of the two stabilizers, computed on the mixed square. -/
def pairing : q.ker →* (π.ker →* A) where
  toFun b := restrict π (t.γ b.val) fun y g l => by
    have e := t.functorLaw b.val y g l
    rw [show q b.val = 1 from b.property,one_mul,div_self',div_eq_one] at e
    exact e
  map_one' := MonoidHom.ext t.gamma_one
  map_mul' b c := MonoidHom.ext (t.gamma_ker_mul b.val c)

theorem rho_section_mul (x : K) (b : q.ker) :
    t.ρ u s (s.rep x * b.val) = t.pairing b := by
  ext h
  rw [rho_apply,map_mul,s.proj,show q b.val = 1 from b.property,mul_one,t.gamma_ker_mul,
    mul_div_cancel_left]
  rfl

/-- Naidu (22) is a bijection provided the stabilizer pairing is perfect
on the character side. -/
def coordinates (p : Function.Bijective t.pairing) : B ≃ (π.ker →* A) × K where
  toFun b := (t.ρ u s b, q b)
  invFun z := s.rep z.2 * ((Equiv.ofBijective t.pairing p).symm z.1).val
  left_inv b := by
    let d : q.ker := ⟨(s.rep (q b))⁻¹ * b,by rw [MonoidHom.mem_ker,map_mul,map_inv,s.proj,inv_mul_cancel]⟩
    have h : s.rep (q b) * d.val = b := mul_inv_cancel_left _ _
    have e := t.rho_section_mul u s (q b) d
    rw [h] at e
    change s.rep (q b) * ((Equiv.ofBijective t.pairing p).symm (t.ρ u s b)).val = _
    rw [e,Equiv.ofBijective_symm_apply_apply,h]
  right_inv z := by
    let d := (Equiv.ofBijective t.pairing p).symm z.1
    change (t.ρ u s (s.rep z.2 * d.val), q (s.rep z.2 * d.val)) = _
    rw [rho_section_mul,map_mul,s.proj,show q d.val = 1 from d.property,mul_one]
    exact Prod.ext ((Equiv.ofBijective t.pairing p).apply_symm_apply _) rfl

/-- Equation (21) on the product set. -/
def multiply (x y : (π.ker →* A) × K) : (π.ker →* A) × K :=
  (t.ν u s x.2 y.2 * x.1.comp (u.conjugate y.2) * y.1,x.2*y.2)

theorem coordinates_mul (p : Function.Bijective t.pairing) (b c : B) :
    t.coordinates u s p (b*c) = t.multiply u s (t.coordinates u s p b) (t.coordinates u s p c) :=
  Prod.ext (t.rho_mul u s b c) (map_mul q b c)

end Data

end CatLib.Naidu
