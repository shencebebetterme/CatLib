/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:34:11 +08:00
-/
module

public import CatLib.Models.GradedVec.LineTensorFiber
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # Support of central graded spaces

The half-braiding with a line of degree `x` identifies conjugate
homogeneous components. Finite support thus forces all degrees to have
finite conjugacy class.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec

open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G]

/-- The crossing with the degree-`x` line takes the component in degree
`a` to the component in degree `b` whenever `x b = a x`. -/
def centerFiberEquiv (Z : Center (GradedVec k G)) {a b x : G} (p : x * b = a * x) :
    Z.1.obj.obj ⟨a⟩ ≃ₗ[k] Z.1.obj.obj ⟨b⟩ := by
  let e := (eval k (a*x)).mapIso (Z.2.β (line k x))
  exact (lineRightFiber Z.1.obj (a := a) (x := x) rfl).trans
    (e.toLinearEquiv.trans (lineLeftFiber Z.1.obj p).symm)

/-- The support of a central graded object is a union of conjugacy classes. -/
theorem mem_support_of_conjugate (Z : Center (GradedVec k G)) {a b x : G}
    (p : x * b = a * x) (h : a ∈ support k G Z.1.obj) : b ∈ support k G Z.1.obj := by
  let : Nontrivial (Z.1.obj.obj ⟨a⟩) := h
  exact (centerFiberEquiv Z p).injective.nontrivial

/-- Every degree that occurs in a central object has a finite conjugacy class. -/
theorem finite_conjugates (Z : Center (GradedVec k G)) {a : G}
    (h : a ∈ support k G Z.1.obj) : (Set.range (fun x : G => x⁻¹ * a * x)).Finite := by
  apply Z.1.property.1.subset
  rintro _ ⟨x, rfl⟩
  exact mem_support_of_conjugate Z (x := x) (by group) h

end CatLib.GradedVec
