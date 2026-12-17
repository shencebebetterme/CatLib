/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:16:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanExchange
public import CatLib.FusionCategory.Frobenius.PentagonExpansion

/-! # Shortening a rank-one cycle by a pentagon exchange -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.Fan
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

variable {S : Set (End ℂ V)} {p : List (End ℂ V)} (mem : ∀ A ∈ p, A ∈ S)
    (prior : Tests S (p.length+2))

omit [FiniteDimensional ℂ V] in
include mem prior in
theorem shift {X Y Z : M} (x : X ∈ S) (y : Y ∈ S) (z : Z ∈ S)
    {a b c : ℂ} (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ic : IsIntegral ℤ c) :
    IsIntegral ℤ (tr (p.prod * ((X + a • 1) * (Y + b • 1) * (Z + c • 1))) -
      tr (p.prod * (X * Y * Z))) := by
  have lower (P Q : M) (hp : Combination S P) (hq : Combination S Q) :
      IsIntegral ℤ (tr (p.prod * (P * Q))) := by
    simpa only [List.prod_append,List.prod_cons,List.prod_nil,mul_one] using
      prior.extend (p ++ [P,Q]) (by
        intro A h
        rcases List.mem_append.mp h with h|h
        · exact Combination.mem (mem A h)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact hp
        exact hq) (by simp)
  have u : Combination S (Y + b • 1) := .add (.mem y) (.smul ib .one)
  have v : Combination S (Z + c • 1) := .add (.mem z) (.smul ic .one)
  have d := ((ia.mul (lower _ _ u v)).add (ib.mul (lower _ _ (.mem x) v))).add
    (ic.mul (lower _ _ (.mem x) (.mem y)))
  convert d using 1
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,map_add,map_smul,
    smul_eq_mul]
  ring

include mem prior in
theorem step (ρ : Representation ℂ G V) (d : Pentagon.Diagram G)
    (rank : ∀ A ∈ S, RankOneOrZero A) (ne : p ≠ [])
    {X Y Z : M} (x : X ∈ S) (y : Y ∈ S) (z : Z ∈ S)
    {a b c : ℂ} (ia : IsIntegral ℤ a) (ib : IsIntegral ℤ b) (ic : IsIntegral ℤ c)
    (ex : ρ d.d = X + a • 1) (ey : ρ d.c = Y + b • 1) (ez : ρ d.b = Z + c • 1)
    (u : Ends ρ p.prod d.a) (v : Ends ρ p.prod d.e)
    (ui : Ends ρ p.prod d.a⁻¹) (vi : Ends ρ p.prod d.e⁻¹) :
    IsIntegral ℤ (tr (p.prod * (X * Y * Z))) ∧
    IsIntegral ℤ (tr (p.prod * (Z * Y * X))) := by
  have eq := congrArg ρ d.exchange
  simp only [map_mul,ex,ey,ez] at eq
  refine coupled ?_ (shift mem prior x y z ia ib ic)
    (shift mem prior z y x ic ib ia) (same u v ui vi eq)
  rw [reverse_prod (rank_one_prod p ne fun A h => rank A (mem A h)) (rank _ x) (rank _ y)
    (rank _ z)]
  have tail (A : M) (h : A ∈ S) : IsIntegral ℤ (tr (p.prod * A)) := by
    simpa using prior (p ++ [A]) (by simp only [List.mem_append,List.mem_singleton]; grind) (by simp)
  have pair (A : M) (h : A ∈ S) : IsIntegral ℤ (tr (A * Y)) := by
    simpa using prior [A,Y] (by simp [h,y]) (by simp)
  exact (((tail _ x).mul (tail _ z)).mul (pair _ x)).mul (pair _ z)

end CatLib.Frobenius.RankOneUpdate.Fan
