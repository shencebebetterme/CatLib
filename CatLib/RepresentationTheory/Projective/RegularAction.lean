/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:36:37 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.LinearAction
public import CatLib.Models.FiniteGroupRepresentations.ModuleTranslation

/-! # The regular twisted representation with its function action (EGNO 7.12.24)

In the regular representation of the twisted subgroup algebra, the basis
vector indexed by `x : L` has weight `x : G` for the algebra of functions on
`G`. Left multiplication translates these weights equivariantly.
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

/-- `kψ[L]` as a left projective representation of `L` via ordinary multiplication. -/
def regularRep : ProjectiveRep ψ :=
  (ofAlgebra hψ h1).obj {
    V := ModuleCat.of k T
    finite := Module.Finite.of_basis (B)
    ρ := Algebra.lmul k T }

local notation "R" => regularRep hψ h1

theorem regularRep_apply (g : L) (z : T) : (R).ρ g z = B g * z := rfl

/-- Functions on `G` act diagonally in the distinguished basis of `kψ[L]`. -/
def regularWeight : (G → k) →ₗ[k] T →ₗ[k] T where
  toFun φ := (B).constr k fun x => φ x.val • B x
  map_add' φ χ := by
    apply (B).ext
    intro x
    simp [add_smul]
  map_smul' r φ := by
    apply (B).ext
    intro x
    simp [smul_smul]

section
omit [Fintype G]

@[simp] theorem regularWeight_basis (φ : G → k) (x : L) :
    regularWeight hψ h1 φ (B x) = φ x.val • B x :=
  (B).constr_basis k _ _

theorem regularWeight_one : regularWeight hψ h1 1 = LinearMap.id := by
  apply (B).ext
  intro x
  simp

theorem regularWeight_mul (φ χ : G → k) : regularWeight hψ h1 (φ * χ) =
    regularWeight hψ h1 φ ∘ₗ regularWeight hψ h1 χ := by
  apply (B).ext
  intro x
  simp [smul_smul, mul_comm]

/-- Covariance of the diagonal action under left translation. -/
theorem regularWeight_translate (g : L) (φ : G → k) (z : T) :
    regularWeight hψ h1 (leftRegular g.val φ) (B g * z) =
      B g * regularWeight hψ h1 φ z := by
  suffices eq : regularWeight hψ h1 (leftRegular g.val φ) ∘ₗ LinearMap.mulLeft k (B g) =
      LinearMap.mulLeft k (B g) ∘ₗ regularWeight hψ h1 φ from LinearMap.congr_fun eq z
  apply (B).ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, regularWeight_basis, basis_mul,
    map_smul, leftRegular_apply, Subgroup.coe_mul, inv_mul_cancel_left]
  exact smul_comm _ _ _

end

/-- The diagonal action is a morphism in the category of projective representations. -/
def regularAction : (FunG) ⊙ₗ (R) ⟶ (R) where
  hom := ModuleCat.ofHom (TensorProduct.lift (regularWeight hψ h1))
  comm g z := by
    let a := TensorProduct.lift (regularWeight hψ h1)
    suffices eq : a ∘ₗ ((FunG) ⊙ₗ (R)).ρ g = (R).ρ g ∘ₗ a from LinearMap.congr_fun eq z
    exact TensorProduct.ext' fun φ x => regularWeight_translate hψ h1 g φ x

/-- The canonical regular twisted module in `Repψ(L)`, with its left `Fun(G,k)` action. -/
def regular : LeftActionModules (ProjectiveRep ψ) (FunG) where
  A := R
  a := regularAction hψ h1
  unit := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change regularWeight hψ h1 1 z = z
    rw [regularWeight_one]; rfl
  assoc := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold'
    intro φ χ z
    exact LinearMap.congr_fun (regularWeight_mul hψ h1 φ χ) z

theorem regular_action_apply (φ : G → k) (z : T) :
    (regular hψ h1).a.hom.hom (φ ⊗ₜ[k] z) = regularWeight hψ h1 φ z := rfl

theorem regular_action_basis (φ : G → k) (x : L) :
    (regular hψ h1).a.hom.hom (φ ⊗ₜ[k] B x) = φ x.val • B x :=
  regularWeight_basis hψ h1 φ x

end CatLib.ProjectiveRep
