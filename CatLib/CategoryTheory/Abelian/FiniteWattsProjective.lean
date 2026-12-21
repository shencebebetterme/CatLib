/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:20:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsTriangles

/-! # Each dual of a bimodule witnesses one-sided projectivity -/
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


def capLeft (x : M.V) : N.V →ₗ[R] R :=
  (relativePair N M x ≫ (ε_ M N).hom).hom.hom

def capRight (y : N.V) :
    letI := rightModule M
    M.V →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := by
  let := rightModule M
  exact {
    toFun x := op (cap M N y x)
    map_add' x z := by
      change op ((ε_ M N).hom.hom.hom (pairAdd N M y (x+z)) : R) = _
      rw [map_add,map_add]
      rfl
    map_smul' a x := by
      change op (cap M N y ((M.action a).asHom.hom.hom x)) = _
      rw [cap,pair,relativePair_action]
      exact congrArg (fun f : (N ⊗ M).V ⟶ (J).V => op (f.hom.hom (pair N M y x) : R))
        ((ε_ M N).comm a) }

include M in
theorem projective_left : Module.Projective R N.V := by
  obtain ⟨l,e⟩ := pair_sum M N (cup M N)
  apply dual_basis l Prod.snd (fun i => capLeft M N i.1)
  intro y
  have h := (congrArg (turn M N y) e).trans (turn_cup M N y)
  simpa only [map_list_sum,List.map_map,Function.comp_def,turn_pair] using! h

include N in
theorem projective_right :
    letI := rightModule M
    Module.Projective Rᵐᵒᵖ M.V := by
  let := rightModule M
  obtain ⟨l,e⟩ := pair_sum M N (cup M N)
  apply dual_basis l Prod.fst (fun i => capRight M N i.2)
  intro x
  have h := (congrArg (bend M N x) e).trans (bend_cup M N x)
  simpa only [map_list_sum,List.map_map,Function.comp_def,bend_pair] using! h

theorem biproj [HasLeftDual M] [HasRightDual M] : Biproj M :=
  ⟨projective_left (ᘁM) M,projective_right M (Mᘁ)⟩

end CatLib.FiniteEilenbergWatts
