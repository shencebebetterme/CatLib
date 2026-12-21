/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:01:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Reflexive
public import Mathlib.CategoryTheory.Monad.Monadicity

/-! # The reflexive pairs computing extension of scalars for monads -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] {T P : Monad C} (f : T ⟶ P)
local notation "R" => Monad.algebraFunctorOfMonadHom f

variable (M : T.Algebra)

def action : P.free.obj (T.obj M.A) ⟶ P.free.obj M.A :=
  (P.adj.homEquiv _ _).symm (f.app M.A)

theorem action_f : (action f M).f = P.map (f.app M.A) ≫ P.μ.app M.A := by
  change P.map (f.app M.A) ≫ P.map (𝟙 _) ≫ P.μ.app M.A = _
  rw [P.map_id,id_comp]

instance : IsReflexivePair (P.free.map M.a) (action f M) := by
  apply IsReflexivePair.mk' (P.free.map (T.η.app M.A))
  · rw [← P.free.map_comp,M.unit]
    exact P.free.map_id M.A
  · apply Monad.Algebra.Hom.ext
    change P.map (T.η.app M.A) ≫ (action f M).f = 𝟙 _
    rw [action_f,← P.map_comp_assoc,f.app_η,P.right_unit]

def HasPairs := ∀ M : T.Algebra, HasCoequalizer (P.free.map M.a) (action f M)

theorem compatible {N : P.Algebra} (g : P.free.obj M.A ⟶ N) :
    P.free.map M.a ≫ g = action f M ≫ g ↔
    T.map (P.adj.homEquiv _ _ g) ≫ ((R).obj N).a = M.a ≫ P.adj.homEquiv _ _ g := by
  rw [← (P.adj.homEquiv _ _).injective.eq_iff,P.adj.homEquiv_naturality_left,
    P.adj.homEquiv_naturality_right (action f M),action,Equiv.apply_symm_apply]
  change _ = f.app M.A ≫ g.f ↔
    T.map (P.adj.homEquiv _ _ g) ≫ f.app N.A ≫ N.a = _
  erw [f.naturality_assoc]
  have h : P.map (P.adj.homEquiv _ _ g) ≫ N.a = g.f := by
    have t := congrArg Monad.Algebra.Hom.f ((P.adj.homEquiv _ _).symm_apply_apply g)
    change P.map (P.adj.homEquiv _ _ g) ≫ P.map (𝟙 N.A) ≫ N.a = g.f at t
    erw [P.map_id,id_comp] at t
    exact t
  rw [h,eq_comm]

end CatLib.Bimonad.Cross
