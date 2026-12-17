/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:29 +08:00
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Module.Opposite

/-! # The kernel of a small extension as a residue vector space

In mixed characteristic the residue field need not be a subring of
the local ring. Its action on the small kernel is nevertheless
well-defined: any two lifts act in the same way.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine

/-- A surjective residue map killing the action on the kernel of π. -/
structure ResidueKernel {S T k : Type} [CommRing S] [CommRing T] [Field k]
    (π : S →+* T) (ρ : S →+* k) : Prop where
  surj : Function.Surjective ρ
  small : ∀ a b : S, ρ a = 0 → π b = 0 → a * b = 0

namespace ResidueKernel
variable {S T k : Type} [CommRing S] [CommRing T] [Field k]
    {π : S →+* T} {ρ : S →+* k} (h : ResidueKernel π ρ)

def scale (c : k) (x : RingHom.ker π) : RingHom.ker π :=
  ⟨(h.surj c).choose * x.val,Ideal.mul_mem_left _ _ x.property⟩

theorem scale_apply (a : S) (x : RingHom.ker π) :
    (h.scale (ρ a) x).val = a * x.val := by
  apply sub_eq_zero.mp
  change (h.surj (ρ a)).choose * x.val - _ = 0
  rw [← sub_mul]
  exact h.small _ _ (by rw [map_sub,(h.surj _).choose_spec,sub_self]) x.property

/-- The canonical residue-field vector space structure on the kernel. -/
@[instance_reducible] def moduleKer : Module k (RingHom.ker π) where
  smul := h.scale
  one_smul x := Subtype.ext ((show (h.scale 1 x).val = _ by
    rw [← map_one ρ,h.scale_apply,one_mul]) : (h.scale 1 x).val = x.val)
  mul_smul c d x := by
    obtain ⟨a,rfl⟩ := h.surj c
    obtain ⟨b,rfl⟩ := h.surj d
    apply Subtype.ext
    change (h.scale (ρ a * ρ b) x).val = (h.scale (ρ a) (h.scale (ρ b) x)).val
    rw [← map_mul,h.scale_apply,h.scale_apply,h.scale_apply,mul_assoc]
  smul_zero c := Subtype.ext (mul_zero (h.surj c).choose)
  smul_add c x y := Subtype.ext (mul_add _ x.val y.val)
  add_smul c d x := by
    obtain ⟨a,rfl⟩ := h.surj c
    obtain ⟨b,rfl⟩ := h.surj d
    apply Subtype.ext
    change (h.scale (ρ a + ρ b) x).val = (h.scale (ρ a) x).val + (h.scale (ρ b) x).val
    rw [← map_add,h.scale_apply,h.scale_apply,h.scale_apply,add_mul]
  zero_smul x := by
    apply Subtype.ext
    change (h.scale 0 x).val = 0
    rw [← map_zero ρ,h.scale_apply,zero_mul]

/-- All lifts of the residue act by ordinary multiplication. -/
theorem smul_val (a : S) (x : RingHom.ker π) :
    letI := h.moduleKer
    (ρ a • x).val = a * x.val := h.scale_apply a x

/-- Reuse the same action as a right action. -/
@[instance_reducible] def moduleOpposite : Module kᵐᵒᵖ (RingHom.ker π) :=
  letI := h.moduleKer
  Module.compHom _ ((RingHom.id k).fromOpposite (fun _ _ => mul_comm ..))

theorem central :
    letI := h.moduleKer
    letI := h.moduleOpposite
    IsCentralScalar k (RingHom.ker π) := by
  let := h.moduleKer
  let := h.moduleOpposite
  exact ⟨fun _ _ => rfl⟩

end ResidueKernel
end CatLib.Affine
