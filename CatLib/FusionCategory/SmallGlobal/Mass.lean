/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:16:50 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Weights
public import CatLib.NumberTheory.FixedField

/-! # The only candidate Perron dimensions at categorical dimension eight -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
open QuadraticCharacter
local notation "R" => Real.sqrt 2
local notation "f" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "v" => (fun i : SimpleClass C => (fusionFPDim ℂ (SimpleClass.rep i) : ℂ))

theorem root_bounds : 7/5 < R ∧ R < 3/2 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

theorem short_weight {a b : ℤ} (pos : 0 < (a:ℝ)+b*R) (sm : (a:ℝ)+b*R < 1)
    (pos' : 0 < (a:ℝ)-b*R) (bound : (a:ℝ)+b*R+(a-b*R) ≤ 6) :
    a = 2 ∧ b = -1 ∨ a = 3 ∧ b = -2 := by
  obtain ⟨lo,hi⟩ := root_bounds
  have ap : 0 < a := by exact_mod_cast (show 0 < (a:ℝ) by linarith)
  have au : a ≤ 3 := by exact_mod_cast (show (a:ℝ) ≤ 3 by linarith)
  have bn : b < 0 := by
    by_contra! h
    have h' : (1:ℝ) ≤ a := by exact_mod_cast ap
    linarith [show 0 ≤ (b:ℝ)*R by positivity]
  have bl : -2 ≤ b := by
    by_contra! h
    have h' : (b:ℝ) ≤ -3 := by exact_mod_cast (show b ≤ -3 by omega)
    nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at * <;> linarith

include hs in
theorem eight_mass (dim : (∑ i, d i ^ 2) = (8:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ τ : ℂ ≃+* ℂ, τ F ≠ F ∧
      ((D = 8 + 4*R ∧ τ F = (↑(8 - 4*R : ℝ) : ℂ)) ∨
       (D = 24 + 16*R ∧ τ F = (↑(24 - 16*R : ℝ) : ℂ))) ∧
      ∀ i : L, ∃ a b : ℤ, fusionFPDim ℂ i.rep = (a:ℝ) + b*R ∧
        τ (v i) = (↑((a:ℝ) - b*R) : ℂ) := by
  obtain ⟨τ,move,coord⟩ := eight_radical P hs dim nw
  have le : 8 ≤ D := by
    have u := norm_sum_le Finset.univ (fun i : L => d i ^ 2)
    rw [dim,show ‖(8:ℂ)‖ = 8 by norm_num] at u
    rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl L)]
    refine u.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_galois_pivotalDimension_le P AlgEquiv.refl i) _
  have gt : 8 < D := lt_of_le_of_ne le fun h => nw ⟨8,by norm_num; exact h.symm⟩
  have nz : F ≠ 0 := of_perron.ne
  have int := dimension_div_perron (fun i : L => P.iso.app i.rep)
  rw [intrinsic_eq_spherical _ P hs,dim] at int
  obtain ⟨a,b,x,y⟩ := coord (8/F) (div_mem (by norm_num) (mem_adjoin_simple_self ℚ _)) int
  let u := (a:ℝ)+b*R
  let w := (a:ℝ)-b*R
  have vx : (u:ℂ)*F = 8 := by
    have t : (u:ℂ) = 8/F := by simpa [u] using x.symm
    rw [t,div_mul_cancel₀ _ nz]
  have vy : (w:ℂ)*τ F = 8 := by
    have t : (w:ℂ) = τ (8/F) := by simpa [w] using y.symm
    rw [t,← map_mul,div_mul_cancel₀ _ nz,map_ofNat]
  have xu : u*D = 8 := by exact_mod_cast vx
  have pu : 0 < u := by nlinarith
  have su : u < 1 := by nlinarith
  obtain ⟨z,pz,hz⟩ := real_perron (C := C) τ
  have xw : w*z = 8 := by rw [hz] at vy; exact_mod_cast vy
  have pw : 0 < w := by nlinarith
  have alt : a = 2 ∧ b = -1 ∨ a = 3 ∧ b = -2 :=
    short_weight pu su pw (weight_upper P hs dim τ move vx vy)
  refine ⟨τ,move,?_,fun i => ?_⟩
  · rw [hz]
    have eq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left
      constructor
      · apply mul_left_cancel₀ pu.ne'
        rw [xu]
        norm_num [u]
        nlinarith
      · apply congrArg Complex.ofReal
        apply mul_left_cancel₀ pw.ne'
        rw [xw]
        norm_num [w]
        nlinarith
    · right
      constructor
      · apply mul_left_cancel₀ pu.ne'
        rw [xu]
        norm_num [u]
        nlinarith
      · apply congrArg Complex.ofReal
        apply mul_left_cancel₀ pw.ne'
        rw [xw]
        norm_num [w]
        nlinarith
  · have low : 4 ≤ u+w := by
      rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [u,w] <;> linarith
    have inc : K ≤ algebraicClosure ℚ ℂ :=
      adjoin_simple_le_iff.mpr (mem_algebraicClosure_iff'.mpr (of_perron (C := C)).dn.choose.tower_top)
    have memi : v i ∈ K := by
      apply mem_of_fixed_complex _ inc (mem_algebraicClosure_iff'.mpr (perron_int i).tower_top)
      intro σ fix
      have e := weight_unique P hs dim τ move vx vy low σ (fix _ (mem_adjoin_simple_self ℚ _))
      simpa using DFunLike.congr_fun e (GrothendieckRing.of i.rep)
    obtain ⟨j,k,e,t⟩ := coord _ memi (perron_int i)
    exact ⟨j,k,by apply Complex.ofReal_injective; simpa using e,by simpa using t⟩

end CatLib.SmallGlobal
