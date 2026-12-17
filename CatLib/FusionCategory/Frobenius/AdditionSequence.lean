/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:30:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeterminantChange

/-! # The addition sequence for two subspaces

The first map identifies the intersection isometrically with the
kernel of addition. The restricted norm on the sum is bounded by the
quotient norm from the product, as needed for the determinant defect
in §7 of Hexagon 2612.01644v2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (A B : Submodule k V)

/-- The signed diagonal of the intersection. -/
def signedDiagonal : ↥(A ⊓ B) →ₗ[k] (A × B) :=
  (Submodule.inclusion inf_le_left).prod (-(Submodule.inclusion inf_le_right))

/-- Addition with codomain the sum of the two subspaces. -/
def addition : (A × B) →ₗ[k] ↥(A ⊔ B) :=
  (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)

@[simp] theorem signedDiagonal_fst (x : ↥(A ⊓ B)) :
    ((signedDiagonal A B x).1 : V) = (x : V) := rfl

@[simp] theorem signedDiagonal_snd (x : ↥(A ⊓ B)) :
    ((signedDiagonal A B x).2 : V) = -(x : V) := rfl

@[simp] theorem addition_coe (y : A × B) :
    (addition A B y : V) = (y.1 : V) + (y.2 : V) := rfl

theorem signedDiagonal_injective : Function.Injective (signedDiagonal A B) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : A × B => (z.1 : V)) h)

@[simp] theorem addition_signedDiagonal (x : ↥(A ⊓ B)) :
    addition A B (signedDiagonal A B x) = 0 := by
  apply Subtype.ext
  simp

theorem signedDiagonal_addition_exact :
    Function.Exact (signedDiagonal A B) (addition A B) := by
  intro y
  constructor
  · intro hy
    have hh : (y.1 : V) + (y.2 : V) = 0 := congrArg Subtype.val hy
    have hb : (y.1 : V) ∈ B := (eq_neg_of_add_eq_zero_left hh).symm ▸ B.neg_mem y.2.property
    refine ⟨⟨y.1, y.1.property, hb⟩, Prod.ext rfl (Subtype.ext ?_)⟩
    exact (eq_neg_of_add_eq_zero_right hh).symm
  · rintro ⟨x, rfl⟩
    exact addition_signedDiagonal A B x

theorem addition_surjective : Function.Surjective (addition A B) := by
  intro z
  obtain ⟨x, y, hxy⟩ := Submodule.mem_sup'.mp z.property
  exact ⟨(x,y), Subtype.ext hxy⟩

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (d : Basis ι k V) (e : Basis κ k A) (f : Basis μ k B)
    (he : ∀ x : A, coordSupNorm v e x = coordSupNorm v d (x : V))
    (hf : ∀ y : B, coordSupNorm v f y = coordSupNorm v d (y : V))

@[simp] theorem coordSupNorm_neg (x : V) :
    coordSupNorm v d (-x) = coordSupNorm v d x := by
  have h (z : V) : coordSupNorm v d (-z) ≤ coordSupNorm v d z := by
    rw [coordSupNorm_le_iff]
    intro i
    rw [map_neg, Finsupp.neg_apply, v.map_neg]
    exact coeff_le_coordSupNorm v d z i
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

include he hf

/-- The kernel carries the ambient restricted norm on the intersection. -/
theorem signedDiagonal_isometry (x : ↥(A ⊓ B)) :
    coordSupNorm v (e.prod f) (signedDiagonal A B x) = coordSupNorm v d (x : V) := by
  rw [coordSupNorm_prod, he, hf, signedDiagonal_fst, signedDiagonal_snd,
    coordSupNorm_neg, max_self]

include hv in
theorem addition_contractive (y : A × B) :
    coordSupNorm v d (addition A B y : V) ≤ coordSupNorm v (e.prod f) y := by
  rw [coordSupNorm_prod, he, hf, addition_coe]
  exact coordSupNorm_add v hv d _ _

end CatLib.Frobenius
