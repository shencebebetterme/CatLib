/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:22 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Double
public import CatLib.TwoCategory.Pointed.Pentagon.Subgroup
public import CatLib.Models.GradedVec.Twist.DoubleLagrangian

/-! # Subgroup boundaries in a fixed holonomy sector

A boundary supported on `S` with three-cochain `j` has residual symmetry
`S ∩ C_G(g)` at flux `g ∈ S`. The multiplication on this subgroup is the
second-degree cochain `θ_g(j)`. It cancels the transgressed associator
even when `j` is not itself a cocycle. We construct the corresponding
module category and a Lagrangian algebra in the reduced twisted double.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory
universe u v

/-- Intersection with the centralizer, as a subgroup of the latter. -/
def residual {G : Type*} [Group G] {S : Subgroup G} (g : S) : Subgroup (Stab g.val) :=
  S.comap (Stab g.val).subtype

namespace Boundary
variable {G : Type u} [Group G] {S : Subgroup G} (g : S)

/-- The same residual group viewed in `S`. -/
def inside : residual g ≃* Stab g where
  toFun x := ⟨⟨x.val.val, x.property⟩, Subgroup.mem_centralizer_singleton_iff.mpr
    (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.val.property))⟩
  invFun x := ⟨⟨x.val.val, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp x.property))⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

section Scalar
variable {A : Type v} [CommGroup A] {π : G → G → G → G → A}
    (t : Pentagon.Trivialization π S)

/-- Boundary multiplication obtained by inserting `g` in the three-cochain. -/
def product (x y : residual g) : A := doubleTheta t.j g (inside g x) (inside g y)

/-- The same formula defines an algebra on the residual subgroup.
The sign in the loop boundary formula cancels the associator. -/
theorem associative :
    IsSubgroupAlgebraCochain (transgress π g.val) (residual g) (product g t) := by
  intro x y z
  let a := inside g x
  let b := inside g y
  let c := inside g z
  have e : transgress π g.val x y z = transgress (fourCoboundary t.j) g a b c := by
    rw [transgress_apply, transgress_apply, ← t.boundary, ← t.boundary, ← t.boundary, ← t.boundary]
    rfl
  rw [e]
  change doubleTheta t.j g a b * doubleTheta t.j g (a*b).val c =
    loop (fourCoboundary t.j) g a b c * (doubleTheta t.j g b c * doubleTheta t.j g a (b*c).val)
  rw [loop_coboundary, fixed, Subgroup.coe_mul, Subgroup.coe_mul, div_mul_cancel, mul_comm]

/-- If an ambient four-cochain is pointwise trivial on the subgroup, the
constant three-cochain is a normalized trivialization. -/
def flat (e : ∀ a b c d : S, π a b c d = 1) : Pentagon.Trivialization π S where
  j _ _ _ := 1
  normalized := ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
  boundary a b c d := by simp [e, fourCoboundary]

/-- Every such subgroup sector admits the indicated coherent transport
on any choice of orbit coordinates. -/
theorem transport (h : IsFourCocycle π) {I : Type*} (s : I → G) :
    Orbit.Coherent s π (Orbit.induce s π (product g t)) :=
  Orbit.coherent_induce s h (associative g t)

end Scalar

section Linear
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Finite G]
    {π : G → G → G → G → kˣ} (h : IsFourCocycle π)
    (t : Pentagon.Trivialization π S)

/-- A boundary sector realized on modules over the residual subgroup algebra. -/
def sector : Sector h g.val :=
  Rep.induce (transgress_cocycle h g.val) _ _ (associative g t)

theorem simple : SimpleObject (sector g h t) :=
  Rep.simple_induce _ _ _ (associative g t)

/-- Simple objects of the underlying linear category are residual cosets. -/
def labels : ((↥(Stab g.val)) ⧸ residual g) ≃ SimpleClass (sector g h t) :=
  Rep.cosets _ _ _ (associative g t)

variable (n : Normalized π) [Fintype (Stab g.val)]

/-- The full center of the same algebra, as an actual algebra in the
representation category of the reduced double. -/
abbrev condensate : Mon (Lines h n g.val) :=
  TwistedDouble.subgroupLagrangian _ _ _ _ (associative g t)

omit [Finite G] in
theorem lagrangian : IsLagrangianAlgebra k (condensate g h t n).X :=
  TwistedDouble.subgroupLagrangian_lagrangian _ _ _ _ (associative g t)

end Linear
end Boundary
end CatLib.TwoCategory.Pointed
