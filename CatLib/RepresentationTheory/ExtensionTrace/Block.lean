/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:21:28 +08:00
-/
module

public import CatLib.RepresentationTheory.ExtensionTrace.Cocycles

/-! # Lifting rank-one operators to detect self-extensions -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionTrace
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k A V : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] End k V)

/-- A linear section on one simple block. The other blocks must vanish,
so all mixed multiplication identities hold modulo the radical. -/
structure Block where
  lift : End k V →ₗ[k] A
  section_eq (t) : ρ (lift t) = t
  left (a : A) (t) : a * lift t - lift (ρ a * t) ∈ Ring.jacobson A
  right (t) (a : A) : lift t * a - lift (t * ρ a) ∈ Ring.jacobson A
  kill (x : A) : x ∈ Ring.jacobson A → ρ x = 0

namespace Block
variable {ρ} (s : Block ρ) (u : V) (l : Dual k V)
def column : V →ₗ[k] A where
  toFun v := s.lift (l.smulRight v)
  map_add' x y := by rw [show l.smulRight (x+y) = l.smulRight x + l.smulRight y by ext; simp, map_add]
  map_smul' r x := by rw [show l.smulRight (r • x) = r • l.smulRight x by ext; simp only [LinearMap.smulRight_apply,LinearMap.smul_apply]; rw [smul_comm r], map_smul]; rfl

def row : Dual k V →ₗ[k] A where
  toFun f := s.lift (f.smulRight u)
  map_add' f g := by rw [show (f+g).smulRight u = f.smulRight u + g.smulRight u by ext; simp [add_smul], map_add]
  map_smul' r f := by rw [show (r • f).smulRight u = r • f.smulRight u by ext; simp [smul_smul],map_smul]; rfl

theorem column_rel (a : A) (v : V) :
    a * s.column l v - s.column l (ρ a v) ∈ Ring.jacobson A := by
  have h := s.left a (l.smulRight v)
  rw [show ρ a * l.smulRight v = l.smulRight (ρ a v) by ext; simp] at h
  exact h

theorem row_rel (a : A) (f : Dual k V) :
    s.row u f * a - s.row u (f.comp (ρ a)) ∈ Ring.jacobson A := s.right (f.smulRight u) a

variable (hu : l u = 1)

include hu in
theorem column_eval (v : V) : ρ (s.column l v) u = v := by
  change ρ (s.lift _) u = _
  rw [s.section_eq,LinearMap.smulRight_apply,hu,one_smul]

include hu in
theorem column_row (v : V) (f : Dual k V) :
    s.column l v * s.row u f - s.lift (f.smulRight v) ∈ Ring.jacobson A := by
  have h := s.left (s.column l v) (f.smulRight u)
  rw [show ρ (s.column l v) * f.smulRight u = f.smulRight v by
    ext; simp [End.mul_apply,s.column_eval u l hu]] at h
  exact h

include s hu in
/-- Restriction to the radical detects the class. -/
theorem inner_of_zero (d : cocycles ρ) (z : ∀ x ∈ Ring.jacobson A, d.val x = 0) :
    ExtensionTrace.mk ρ d = 0 := by
  let t : End k V := (LinearMap.applyₗ u).comp (d.val.comp (s.column l))
  suffices h : inner ρ t = d from by rw [← h]; exact (Submodule.Quotient.mk_eq_zero (boundaries ρ)).mpr ⟨t,rfl⟩
  apply val_injective ρ
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro v
  have e := z _ (s.column_rel l a v)
  rw [map_sub,leibniz,sub_eq_zero] at e
  change d.val (s.column l (ρ a v)) u - ρ a (d.val (s.column l v) u) = d.val a v
  rw [← e,LinearMap.add_apply,End.mul_apply,End.mul_apply,s.column_eval u l hu,add_sub_cancel_right]

end Block
end CatLib.ExtensionTrace
