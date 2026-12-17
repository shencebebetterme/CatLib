/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:21:27 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
public import CatLib.GroupTheory.TwistedActionAlgebra
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # The associative algebra of the twisted quantum double

The conjugation action groupoid with transgressed cocycle θ gives the DPR
algebra D^ω(G). Its basis E(g,x) has one element for each pair in G × G.
See Dijkgraaf–Pasquier–Roche, *Quasi Hopf algebras, group cohomology and
orbifold models*, and Witherspoon, *The representation ring of the twisted
quantum double of a finite group*, §1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open scoped BigOperators Classical
universe u v
variable {G : Type u} {k : Type v} [Group G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The conjugation action on labels sends (x,g) to xgx⁻¹. -/
abbrev action (G : Type*) [Group G] : G →* Equiv.Perm G :=
  (MulAut.toPerm G).comp MulAut.conj

include h n in
/-- A normalized associator gives a normalized two-cocycle on the conjugation groupoid. -/
theorem thetaCocycle : IsActionGroupoidCocycle (action G) (doubleTheta ω) where
  left_unit g y := by simp [doubleTheta, n.left, n.middle]
  right_unit g x := by simp [doubleTheta, n.right, n.middle]
  assoc := doubleTheta_cocycle h

variable [Fintype G]

/-- The DPR algebra, realized by the regular representation of the twisted
conjugation groupoid. Its multiplication is ordinary composition of operators. -/
abbrev Algebra := TwistedActionAlgebra.algebra (action G) (doubleTheta ω) (thetaCocycle h n)

/-- E(g,x) corresponds to the arrow x⁻¹gx → g and gives a basis indexed by G × G. -/
def basis : Module.Basis (G × G) k (Algebra h n) :=
  TwistedActionAlgebra.basis (action G) (doubleTheta ω) (thetaCocycle h n)

/-- E(g,x)E(t,y) vanishes unless t = x⁻¹gx, in which case it equals θ_g(x,y)E(g,xy). -/
theorem basis_mul (g x t y : G) :
    basis h n (g,x) * basis h n (t,y) = if rightConjugation x g = t then
      ((doubleTheta ω g x y : kˣ) : k) • basis h n (g,x*y) else 0 :=
  TwistedActionAlgebra.basis_mul _ _ _ _ _

/-- The unit decomposes into the degree projections, 1 = ∑_g E(g,1). -/
theorem sum_basis_one : ∑ g : G, basis h n (g,1) = 1 :=
  TwistedActionAlgebra.sum_basis_one _ _ _

/-- The vector-space dimension of D^ω(G) is |G|². -/
theorem finrank : Module.finrank k (Algebra h n) = Fintype.card G ^ 2 := by
  rw [Module.finrank_eq_card_basis (basis h n), Fintype.card_prod, pow_two]

end CatLib.TwistedDouble
