/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:47:20 +08:00
-/
module

public import CatLib.GroupTheory.AffineSymplectic

/-! # A normal abelian kernel in the affine symplectic group -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
open SemidirectProduct Isocategorical
namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic
local notation "G" => p.affine
local notation "A" => p.translations

variable {R : Type} [Group R] (f : (p.affine) →* R)

theorem kill_all {v : V} (n : v ≠ 1) (e : f (inl v) = 1) (x : V) :
    f (inl x) = 1 := by
  have a (w : V) (h : p.form v w ≠ 1) : f (inl w) = 1 := by
    have t : (Sp).subtype (p.transvection w) v = v*w :=
      ite_eq_right (show p.form w v ≠ 1 from fun k => h ((p.sym v w).trans k))
    have q := congrArg f (inl_aut (φ := (Sp).subtype) (p.transvection w) v)
    rw [t,map_mul,map_mul,map_mul,map_mul,e,map_inv,map_inv,one_mul,mul_one,mul_inv_cancel] at q
    exact q
  by_cases h : p.form v x = 1
  · obtain ⟨y,hy⟩ := p.partner n
    have b := a (x*y) (by rw [map_mul,h,one_mul]; exact hy)
    rwa [map_mul,map_mul,a y hy,mul_one] at b
  · exact a x h

/-- Restriction to the symplectic complement is injective whenever the
kernel is abelian. This avoids any simplicity assumption on Sp(V). -/
theorem injective_on_linear
    (comm : ∀ a b, f a = 1 → f b = 1 → a*b = b*a) :
    Function.Injective (f.comp inr) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g h
  change f (inr g) = 1 at h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  change g.val x = x
  by_contra n
  have e : f (inl (g.val x)) = f (inl x) := by
    rw [show g.val x = (Sp).subtype g x from rfl,inl_aut,map_mul,map_mul,map_inv,map_inv,h,
      one_mul,inv_one,mul_one]
  have t := p.kill_all f (div_ne_one.mpr n)
    (by rw [map_div,map_div,e,div_self']) x
  apply n
  apply (inl_injective (φ := (Sp).subtype))
  rw [show g.val x = (Sp).subtype g x from rfl,inl_aut,comm _ _ h t, mul_assoc,
    ← map_mul,mul_inv_cancel,map_one,mul_one]

end BinarySymplectic
end CatLib
