/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:06:57 +08:00
-/
import CatLib.TwoCategory.Pairing.Factorization

/-! A direct client on the evaluation pairing of a product group. -/

noncomputable section
namespace TwoFactorizationTests
open CatLib.TwoCategory.Pairing

variable (A B : Type*) [AddCommGroup A] [AddCommGroup B]

def first : AddSubgroup (A × B) := (AddMonoidHom.snd A B).ker
def second : AddSubgroup (A × B) := (AddMonoidHom.fst A B).ker

theorem first_second : (first A B).IsComplement' (second A B) := by
  apply (AddSubgroup.isComplement_iff_bijective (first A B) (second A B)).mpr
  constructor
  · intro x y h
    have x₁ : x.1.val.2 = 0 := x.1.property
    have x₂ : x.2.val.1 = 0 := x.2.property
    have y₁ : y.1.val.2 = 0 := y.1.property
    have y₂ : y.2.val.1 = 0 := y.2.property
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, x₁, x₂, y₁, y₂, add_zero, zero_add] at h₁ h₂
    exact Prod.ext (Subtype.ext (Prod.ext h₁ (x₁.trans y₁.symm)))
      (Subtype.ext (Prod.ext (x₂.trans y₂.symm) h₂))
  · intro x
    refine ⟨(⟨(x.1,0), rfl⟩, ⟨(0,x.2), rfl⟩), ?_⟩
    simp

variable [Finite A] [Finite B]

def dual : Table (A × B) (AddChar (A × B) ℂ) := AddChar.doubleDualEmb

theorem on_first : Nondegenerate (restrict (dual A B) (first A B)
    (centralizer (transpose (dual A B)) (second A B))) :=
  (restrict_annihilator_iff (dual A B) (first A B)
    (evaluation_nondegenerate _) (second A B)).mpr (first_second A B)

theorem on_second : Nondegenerate (complement (dual A B) (first A B)
    (centralizer (transpose (dual A B)) (second A B))) :=
  complement_nondegenerate _ _ _ (evaluation_nondegenerate _) (on_first A B)

example := matrix_kronecker _ _ _ (on_first (ZMod 2) (ZMod 3))

#print axioms combine_injective_iff
#print axioms factorization_iff
#print axioms factorization_iff_left
#print axioms factorization_iff_right
#print axioms restrict_annihilator_iff
#print axioms complement_nondegenerate
#print axioms complement_iff
#print axioms surfaceEquiv
#print axioms particleEquiv
#print axioms framedS_split
#print axioms matrix_kronecker
#print axioms first_second
#print axioms on_first
#print axioms on_second

end TwoFactorizationTests
