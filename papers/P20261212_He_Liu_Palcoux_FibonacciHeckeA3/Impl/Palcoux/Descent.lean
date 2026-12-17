/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Modal
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Grouped

/-! # Character descent for the actual spherical center -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

open FusionCenter.Restriction
attribute [local instance] centerRigid fusionCategory_center
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (e : Fin 7 ≃ SimpleClass C)
    (rules : categoryTable ℂ e = HeckeCenter.Exceptional.based)
    (d : Data (SimpleClass (Center C)))

local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "T" => twistScalar ℂ R
local notation "L" => SimpleClass (Center C)

include rules in
theorem center_descent
    (q : ∀ i, d.q i = sphericalS p hs (fusionUnitClass ℂ) i)
    (r : ∀ i j, d.r i j = coeff i (e j))
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cop : k.Coprime 5)
    (h : ∀ a : ℕ, 0 < a → ∑ i, d.q i * (d.gamma i : ℂ) * T i ^ (m*k*a) = 0) :
    ∑ i, d.q i * (d.gamma i : ℂ) * T i ^ m = 0 := by
  let := SimpleClass.fintype ℂ C
  let f (n : ℕ) (j : Fin 7) := ∑ i : L, d.q i * (d.r i j : ℂ) * T i ^ n
  have tr : RotationTraces e f := by
    intro b a hb ha X
    obtain ⟨z,iz,hz⟩ := grouped p hs e b a hb ha X
    refine ⟨_,z,iz,?_⟩
    simpa only [f,q,r] using hz
  have eq (n) : sumFun f n = ∑ i, d.q i * (d.gamma i : ℂ) * T i ^ n := by
    simp only [sumFun,f,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    norm_num [Fin.sum_univ_succ,lam,Data.gamma,Data.m,Data.v,Data.z,Data.h]
    simp only [d.four,d.five,Data.v,Data.z,Nat.cast_add]
    ring
  rw [← eq]
  exact descent e rules tr m k hm hk cop fun a ha => (eq _).trans (h a ha)

end Palcoux
end CatLib.MoritaClassification
