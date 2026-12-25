/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:53:25 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Lifts

/-! # The action of tensor-preserving autoequivalences on associator classes

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §3.
The stabilizer at the original constraint is the image of the forgetful map.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C}

namespace Forms
variable {u v w : Structures A} {a b : ProductAut A}

instance : SMul (ProductAut A) (Forms A) :=
  ⟨fun a x => of (push (Quotient.out a) (Quotient.out x))⟩

/-- The action is characterized by existence of a lift between the given representatives. -/
theorem smul_eq_iff : a • of u = of v ↔ Carries a u v := by
  let f : Multiplicative A A := Quotient.out a
  let w : Structures A := Quotient.out (of u)
  have k : Carries a w (push f w) := by
    have e : ProductAut.of f = a := Quotient.out_eq a
    exact e ▸ carries_push f w
  have h : Carries 1 u w := carries_one.mpr (Quotient.out_eq (of u)).symm
  have t : Carries a u (push f w) := (mul_one a) ▸ h.trans k
  exact ⟨fun e => (one_mul a) ▸ t.trans (carries_one.mpr e), fun s => t.unique s⟩

theorem smul_of (f : Multiplicative A A) (u : Structures A) :
    ProductAut.of f • of u = of (push f u) := smul_eq_iff.mpr (carries_push f u)

instance : MulAction (ProductAut A) (Forms A) where
  one_smul x := Quotient.inductionOn x fun _ => smul_eq_iff.mpr (carries_one.mpr rfl)
  mul_smul a b x := by
    obtain ⟨f,rfl⟩ := Quotient.exists_rep a
    obtain ⟨g,rfl⟩ := Quotient.exists_rep b
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    change (ProductAut.of f * ProductAut.of g) • of u = ProductAut.of f • (ProductAut.of g • of u)
    rw [smul_of, smul_of]
    exact smul_eq_iff.mpr ((carries_push g u).trans (carries_push f _))

variable (A) [A.Coherent]

/-- A tensor-preserving equivalence fixes the original class exactly when
it admits a coherent comparison. -/
theorem stabilizer_eq_range :
    MulAction.stabilizer (ProductAut A) (of (original A)) = (TensorAut.forget A).range := by
  ext a
  rw [MulAction.mem_stabilizer_iff, smul_eq_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨TensorAut.of ⟨f.equiv,f.comparison⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨f,rfl⟩ := Quotient.exists_rep g
    exact ⟨⟨f.equiv, f.comparison⟩,rfl⟩

end Forms

end CatLib.Twisting
