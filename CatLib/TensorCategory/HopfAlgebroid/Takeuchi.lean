/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:59:28 +08:00
-/
module

public import CatLib.TensorCategory.HopfAlgebroid.Coproduct

/-! # The Takeuchi condition and the source and target counit identities -/
@[expose] public section
noncomputable section
namespace CatLib.HopfAlgebroid
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open MonoidalCategory Bimonad
universe u v
open scoped ModuleCat
variable (k R A : Type u) [Field k] [Ring R] [Algebra k R] [Ring A] [Algebra k A]
namespace Presentation
open FiniteEilenbergWatts Functor.LaxMonoidal
variable {k R A} [FiniteDimensional k R] [IsNoetherianRing R]
    [MonoidalCategory (FGModuleCat.{u} A)] (p : Presentation k R A) [p.U.Monoidal]
local notation "J" => 𝟙_ (FGModuleCat A)
local notation "G" => regular A
open Functor.Monoidal Functor.OplaxMonoidal
local notation "H" => CategoryTheory.Functor.obj (Presentation.U p) (regular A)

theorem unit_source (r : R) :
    p.unitCoord (p.source r • p.one) = r := by
  change applyMap (η p.U) (p.coord _ _) = _
  rw [coord_source]
  change ((η p.U).hom.hom.hom (r • p.coord _ _)) = _
  rw [map_smul]
  change r * p.unitCoord p.one = _
  rw [unitCoord_one,mul_one]

theorem unit_target (s : Rᵐᵒᵖ) :
    p.unitCoord (p.target s • p.one) = s.unop := by
  change applyMap (η p.U) (p.coord _ _) = _
  rw [coord_target]
  have h := congrArg (fun f : (p.U.obj (J)).V ⟶ regular R => f.hom.hom (p.coord _ p.one))
    ((η p.U).comm s)
  refine h.trans ?_
  change p.unitCoord p.one * s.unop = _
  rw [unitCoord_one,one_mul]

theorem eps_source (a b : A) :
    p.eps (a * p.source (p.eps b)) = p.eps (a*b) := by
  have h : p.source (p.eps b) • p.one = b • p.one :=
    p.unitCoord.injective ((p.unit_source _).trans (p.eps_apply b))
  rw [eps_apply,p.eps_apply (a*b),mul_smul,mul_smul,h]

theorem eps_target (a b : A) :
    p.eps (a * p.target (.op (p.eps b))) = p.eps (a*b) := by
  have h : p.target (.op (p.eps b)) • p.one = b • p.one :=
    p.unitCoord.injective ((p.unit_target _).trans (p.eps_apply b))
  rw [eps_apply,p.eps_apply (a*b),mul_smul,mul_smul,h]

theorem balance (r : R) :
    p.pure (G) (G) (p.target (.op r)) (1 : A) =
      p.pure (G) (G) (1 : A) (p.source r) := by
  have s : p.coord (G) (p.source r) = r • p.coord (G) (1 : A) := by
    simpa only [smul_eq_mul,mul_one] using p.coord_source (G) r (1 : A)
  have t : p.coord (G) (p.target (.op r)) =
      ((H).action (.op r)).asHom.hom.hom (p.coord (G) (1 : A)) := by
    simpa only [smul_eq_mul,mul_one] using p.coord_target (G) (.op r) (1 : A)
  apply (p.tensorCoord _ _).injective
  rw [tensorCoord_pure,tensorCoord_pure,t,s,FiniteEilenbergWatts.pair,FiniteEilenbergWatts.pair,
    relativePair_balance]
  rfl

/-- Right multiplication by x and y in the two factors of A ⊗[R] A. -/
def shift (x y : A) : (H) ⊗ (H) ⟶ (H) ⊗ (H) :=
  p.U.map (element (G) x) ⊗ₘ p.U.map (element (G) y)

def InTakeuchi (z : (H ⊗ H).V) : Prop :=
  ∀ r : R, applyMap (p.shift (p.target (.op r)) 1) z =
    applyMap (p.shift 1 (p.source r)) z

theorem delta_takeuchi (a : A) : p.InTakeuchi (p.delta a) := by
  intro r
  unfold shift
  rw [delta_action,delta_action,balance]

end Presentation
end CatLib.HopfAlgebroid
