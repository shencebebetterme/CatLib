/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:20:16 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsDual
public import CatLib.CategoryTheory.Abelian.FiniteWattsSpan

/-! # The two dual-basis identities for bimodules -/
@[expose] public section
noncomputable section
namespace CatLib.FiniteEilenbergWatts
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open scoped ModuleCat
open MulOpposite
variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
variable [FiniteDimensional k R] [IsNoetherianRing R] (M N : FiniteBimodule k R)
local notation "J" => 𝟙_ (FiniteBimodule k R)
variable [ExactPairing M N]

def cap (y : N.V) (x : M.V) : R :=
  (ε_ M N).hom.hom.hom (pair N M y x)

def cup : (M ⊗ N).V := (η_ M N).hom.hom.hom baseOne

def bend (x : M.V) : (M ⊗ N).V →ₗ[R] M.V :=
  (relativePair (M ⊗ N) M x ≫
    ((α_ M N M).hom ≫ M ◁ ε_ M N ≫ (ρ_ M).hom).hom).hom.hom

def turn (y : N.V) : (M ⊗ N).V →+ N.V :=
  (( (α_ N M N).inv ≫ ε_ M N ▷ N ≫
    (λ_ N).hom).hom.hom.hom.toAddMonoidHom).comp (pairAdd N (M ⊗ N) y)

theorem bend_cup (x : M.V) : bend M N x (cup M N) = x := by
  have h : η_ M N ▷ M ≫ (α_ M N M).hom ≫ M ◁ ε_ M N ≫ (ρ_ M).hom = (λ_ M).hom := by
    rw [ExactPairing.evaluation_coevaluation_assoc,Iso.inv_hom_id,comp_id]
  have e : (η_ M N ▷ M).hom.hom.hom (pair (J) M baseOne x) =
      pair (M ⊗ N) M (cup M N) x := by
    rw [← tensorHom_id]
    exact pair_map (η_ M N) (𝟙 M) _ _
  conv => rhs; rw [← left_pair M x]
  exact (congrArg (fun z => ((α_ M N M).hom ≫ M ◁ ε_ M N ≫
    (ρ_ M).hom).hom.hom.hom z) e.symm).trans
      (congrArg (fun f : (J) ⊗ M ⟶ M => f.hom.hom.hom (pair (J) M baseOne x)) h)

theorem turn_cup (y : N.V) : turn M N y (cup M N) = y := by
  have h : N ◁ η_ M N ≫ (α_ N M N).inv ≫ ε_ M N ▷ N ≫ (λ_ N).hom = (ρ_ N).hom := by
    rw [ExactPairing.coevaluation_evaluation_assoc,Iso.inv_hom_id,comp_id]
  have e : (N ◁ η_ M N).hom.hom.hom (pair N (J) y baseOne) =
      pair N (M ⊗ N) y (cup M N) := by
    rw [← id_tensorHom]
    exact pair_map (𝟙 N) (η_ M N) _ _
  exact (congrArg (fun z => ((α_ N M N).inv ≫ ε_ M N ▷ N ≫
    (λ_ N).hom).hom.hom.hom z) e.symm).trans
      ((congrArg (fun f : N ⊗ (J) ⟶ N => f.hom.hom.hom (pair N (J) y baseOne)) h).trans
        (right_pair N y))

theorem bend_pair (x a : M.V) (b : N.V) :
    bend M N x (pair M N a b) = (M.action (op (cap (R := R) M N b x))).asHom.hom.hom a := by
  have h : (M ◁ ε_ M N).hom.hom.hom (pair M (N ⊗ M) a (pair N M b x)) =
      pair M (J) a (cap (R := R) M N b x) := by
    rw [← id_tensorHom]
    exact pair_map (𝟙 M) (ε_ M N) _ _
  rw [← unit_r,h.symm,← assoc_pair]
  rfl

theorem turn_pair (y b : N.V) (a : M.V) :
    turn M N y (pair M N a b) = cap M N y a • b := by
  have h : (ε_ M N ▷ N).hom.hom.hom (pair (N ⊗ M) N (pair N M y a) b) =
      pair (J) N (cap (R := R) M N y a) b := by
    rw [← tensorHom_id]
    exact pair_map (ε_ M N) (𝟙 N) _ _
  have e : (α_ N M N).inv.hom.hom.hom (pair N (M ⊗ N) y (pair M N a b)) =
      pair (N ⊗ M) N (pair N M y a) b := by
    rw [← assoc_pair]
    exact congrArg (fun f : (N ⊗ M) ⊗ N ⟶ (N ⊗ M) ⊗ N => f.hom.hom.hom (pair (N ⊗ M) N (pair N M y a) b))
      (α_ N M N).hom_inv_id
  rw [← unit_l,← h,← e]
  rfl

end CatLib.FiniteEilenbergWatts
