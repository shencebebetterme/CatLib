/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:39:23 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.RegularSimple

/-! # Recovering the multiplier from the regular twisted module (EGNO 7.12.24)

Endomorphisms commuting with left multiplication are exactly the right
multiplications. The map indexed by `g : L` moves each function weight
`x` to `xg`. In diagrammatic composition order their multiplication
cochain is the given `ψ`.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FiniteGroupRepresentations TannakaDuality.FiniteGroup
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {L : Subgroup G}
    {ψ : L → L → kˣ} (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

local notation "T" => TwistedGroupAlgebra hψ h1
local notation "B" => basis hψ h1
local notation "FunG" => Mon.X (functionAlgebra k G)

local notation "R" => regular hψ h1

/-- The commutant of the left regular representation, evaluated at its unit. -/
def regularRightEquiv : T ≃ₗ[k] ((R).A ⟶ (R).A) where
  toFun a := {
    hom := ModuleCat.ofHom (LinearMap.mulRight k a)
    comm g x := mul_assoc (B g) (x : T) a }
  invFun f := f.hom.hom (1 : T)
  left_inv a := one_mul a
  right_inv f := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro i
    have h := f.comm i (1 : T)
    change f.hom.hom (B i * 1) = B i * (show T from f.hom.hom (1 : T)) at h
    rw [mul_one] at h
    exact h.symm
  map_add' a b := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_add (show T from x) a b
  map_smul' r a := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact mul_smul_comm r (show T from x) a

/-- Right multiplications by the subgroup basis form a basis of the
endomorphism space of the underlying projective representation. -/
def regularBasis : Module.Basis L k ((R).A ⟶ (R).A) :=
  (B).map (regularRightEquiv hψ h1)

theorem regularBasis_apply (g : L) (z : T) :
    (regularBasis hψ h1 g).hom.hom z = z * B g := by
  rw [regularBasis, Module.Basis.map_apply]
  rfl

/-- The normalization `ψ(1,1) = 1` makes the identity basis vector act as the identity. -/
theorem regularBasis_one : regularBasis hψ h1 1 = 𝟙 (R).A := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [regularBasis_apply, basis_one, mul_one]
  rfl

/-- Composing right multiplications in diagrammatic order recovers `ψ(g,h)`. -/
theorem regularBasis_mul (g h : L) :
    regularBasis hψ h1 g ≫ regularBasis hψ h1 h =
      (ψ g h : k) • regularBasis hψ h1 (g * h) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (regularBasis hψ h1 h).hom.hom ((regularBasis hψ h1 g).hom.hom z) =
    (ψ g h : k) • (regularBasis hψ h1 (g * h)).hom.hom z
  rw [regularBasis_apply, regularBasis_apply, regularBasis_apply, mul_assoc, basis_mul,
    mul_smul_comm]

/-- Right multiplication carries the translated action to the original one. -/
theorem regularWeight_right (g : L) (φ : G → k) (z : T) :
    regularWeight hψ h1 (rightRegular g.val φ) z * B g =
      regularWeight hψ h1 φ (z * B g) := by
  suffices e : LinearMap.mulRight k (B g) ∘ₗ regularWeight hψ h1 (rightRegular g.val φ) =
      regularWeight hψ h1 φ ∘ₗ LinearMap.mulRight k (B g) from LinearMap.congr_fun e z
  apply (B).ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, regularWeight_basis, basis_mul,
    map_smul, rightRegular_apply, Subgroup.coe_mul]
  exact smul_comm _ _ _

/-- The degree of right multiplication by the basis vector `g` is precisely `g`. -/
theorem regularBasis_mem (g : L) :
    letI := abelian hψ h1
    letI := linearModuleCategory hψ h1
    regularBasis hψ h1 g ∈ ModuleFrame.degree (R) g.val := by
  let := abelian hψ h1
  let := linearModuleCategory hψ h1
  rw [ModuleFrame.mem_degree_iff]
  apply hom_ext
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ z
  change (regularBasis hψ h1 g).hom.hom (regularWeight hψ h1 (rightRegular g.val φ) z) =
    regularWeight hψ h1 φ ((regularBasis hψ h1 g).hom.hom z)
  rw [regularBasis_apply, regularBasis_apply, regularWeight_right]

end CatLib.ProjectiveRep
