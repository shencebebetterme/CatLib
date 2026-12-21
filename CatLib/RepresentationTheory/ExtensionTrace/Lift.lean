/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:22:31 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Block

/-! # From symmetric forms to derivations on simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] End k V)

variable (k A) in
def symmetricForms (J : Ideal A) : Submodule k (Dual k A) where
  carrier := {f | (∀ a b, f (a*b) = f (b*a)) ∧ (∀ x ∈ J, f x = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf,h⟩ ⟨hg,g'⟩
    exact ⟨fun a b => by simp only [LinearMap.add_apply,hf a b,hg a b],
      fun x hx => by simp only [LinearMap.add_apply,h x hx,g' x hx,add_zero]⟩
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    exact ⟨fun a b => by simp only [LinearMap.smul_apply,hf a b],
      fun x hx => by simp only [LinearMap.smul_apply,h x hx,smul_zero]⟩

abbrev first (k A : Type*) [Field k] [Ring A] [Algebra k A] :=
  symmetricForms k A (Ring.jacobson A)
abbrev second (k A : Type*) [Field k] [Ring A] [Algebra k A] :=
  symmetricForms k A (Ring.jacobson A * Ring.jacobson A)

namespace Block
variable {ρ} (s : Block ρ) (u : V) (l : Dual k V)

/-- The column action defect has values in the radical. -/
def defect : A →ₗ[k] V →ₗ[k] A :=
  (LinearMap.llcomp k V A A).flip (s.column l) ∘ₗ LinearMap.mul k A -
  LinearMap.llcomp k V V A (s.column l) ∘ₗ ρ.toLinearMap

theorem defect_apply (a : A) (v : V) :
    s.defect l a v = a * s.column l v - s.column l (ρ a v) := rfl

theorem defect_mul (a b : A) (v : V) :
    s.defect l (a*b) v = s.defect l a (ρ b v) + a * s.defect l b v := by
  rw [defect_apply,defect_apply,defect_apply,map_mul,End.mul_apply,mul_sub,mul_assoc]
  abel

variable [FiniteDimensional k V] (φ : second k A)

/-- A row paired against the column defect via the symmetric form. -/
def readRow : A →ₗ[k] V :=
  (evalEquiv k V).symm.toLinearMap ∘ₗ
    ((LinearMap.llcomp k A A k φ.val ∘ₗ LinearMap.mul k A) ∘ₗ s.row u).flip

theorem readRow_apply (x : A) (f : Dual k V) :
    f (s.readRow u φ x) = φ.val (s.row u f * x) :=
  apply_evalEquiv_symm_apply k V _ _

theorem readRow_mul (a x : A) (hx : x ∈ Ring.jacobson A) :
    s.readRow u φ (a*x) = ρ a (s.readRow u φ x) := by
  apply (evalEquiv k V).injective
  apply LinearMap.ext
  intro f
  change f (s.readRow u φ (a*x)) = (f.comp (ρ a)) (s.readRow u φ x)
  have h := φ.property.2 _ (Ideal.mul_mem_mul (s.row_rel u a f) hx)
  rw [sub_mul,map_sub,mul_assoc,sub_eq_zero] at h
  rw [readRow_apply,readRow_apply,h]

/-- Construct (6.18) from a symmetric form without any multiplicative
section or division by the dimension of the simple. -/
def derive : cocycles ρ :=
  show ↥(space ρ) from ⟨LinearMap.llcomp k V A V (s.readRow u φ) ∘ₗ s.defect l,by
    intro a b
    apply LinearMap.ext
    intro v
    change s.readRow u φ (s.defect l (a*b) v) =
      s.readRow u φ (s.defect l a (ρ b v)) + ρ a (s.readRow u φ (s.defect l b v))
    rw [defect_mul,map_add,s.readRow_mul u φ a (s.defect l b v) (s.column_rel l b v)]⟩

theorem derive_entry (hu : l u = 1) (x : A) (hx : x ∈ Ring.jacobson A)
    (v : V) (f : Dual k V) :
    f ((s.derive u l φ).val x v) = φ.val (x * s.lift (f.smulRight v)) := by
  change f (s.readRow u φ (s.defect l x v)) = _
  have h := φ.property.2 _ (Ideal.mul_mem_mul hx (s.column_row u l hu v f))
  rw [mul_sub,map_sub,sub_eq_zero] at h
  rw [readRow_apply,defect_apply,s.kill _ hx,LinearMap.zero_apply,map_zero,sub_zero,
    φ.property.1,mul_assoc,h]

end Block
end CatLib.ExtensionTrace
