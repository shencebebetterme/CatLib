/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:40:56 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra

/-! # Invariants and invariant retractions of the algebra of functions -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable (k G : Type u) [Field k] [Group G] [Fintype G]

/-- An invariant function on the left regular G-set is uniquely specified
by its value at the identity. -/
def functionUnitEquiv : (𝟙_ (FDRep k G) ⟶ functions k G) ≃ₗ[k] k where
  toFun f := f.hom.hom.hom (1 : k) (1 : G)
  invFun a := a • constant k G
  left_inv f := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext g
    have atOne := congrArg (fun t => t.hom.hom (1 : k) g) (f.comm g)
    change f.hom.hom.hom 1 g = f.hom.hom.hom 1 (g⁻¹ * g) at atOne
    rw [inv_mul_cancel] at atOne
    change f.hom.hom.hom 1 1 * a = f.hom.hom.hom a g
    have ha := congrArg (fun p : G → k => p g) (f.hom.hom.hom.map_smul a (1 : k))
    change f.hom.hom.hom (a * 1) g = a * f.hom.hom.hom 1 g at ha
    rw [mul_one, atOne, mul_comm] at ha
    exact ha.symm
  right_inv a := by change a * 1 = a; rw [mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If the constants admit a G-equivariant retraction, the group order is
nonzero in the ground field. The values on all delta functions coincide. -/
theorem card_ne_zero_of_constant_split (p : functions k G ⟶ 𝟙_ (FDRep k G))
    (h : constant k G ≫ p = 𝟙 _) : (Fintype.card G : k) ≠ 0 := by
  let B := Pi.basisFun k G
  have all (g : G) : p.hom.hom.hom (B g) = p.hom.hom.hom (B 1) := by
    have tr := congrArg (fun t => t.hom.hom (B 1)) (p.comm g)
    change p.hom.hom.hom (leftRegular g (B 1)) = p.hom.hom.hom (B 1) at tr
    rw [leftRegular_basis k G, mul_one] at tr
    exact tr
  have expand : ∑ g : G, B g = (1 : G → k) := by
    simpa [B] using (Pi.basisFun k G).sum_repr (1 : G → k)
  have unit := congrArg (fun f => f.hom.hom.hom (1 : k)) h
  change p.hom.hom.hom (1 : G → k) = 1 at unit
  rw [← expand, map_sum, Finset.sum_congr rfl fun g _ => all g, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at unit
  intro zero
  simp [zero] at unit

end CatLib.FiniteGroupRepresentations
