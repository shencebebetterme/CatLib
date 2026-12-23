/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:48:21 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedRows
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureBalance
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.FusionCategory.Indicators.SecondIndicator

/-! # Twist moments of the two quadratic rows -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
local notation "S" => (r).sMatrix ℂ
local notation "T" => twistScalar ℂ (r)

include W h

theorem twist_permutation :
    ∃ π : Equiv.Perm L, (∀ i, W.σ (W.σ (T i)) = T (π i)) ∧ (∀ i, A i = A (π i)) ∧
      ∀ i, (A i : ℂ) * D i = A (π i) * E (π i) := by
  obtain ⟨π,_,_,ae,q⟩ := W.signed_rows h
  have dim (i : L) : D z * W.σ (D i) = (if A i = 0 then -1 else 1) * D (π i) := by
    simpa only [sMatrix_swap (r) _ (u),sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] using q i (u)
  refine ⟨π,?_,ae,?_⟩
  · intro i
    apply centerSquaredTwistSymmetry p W.hs (r) (centerBraidingTwist_induced p) W.σ.toRingEquiv i
    apply RingHom.ext
    intro Y
    rw [← (simpleBasis (C:=Center C) ℂ).sum_repr Y]
    simp only [map_sum,map_zsmul]
    refine sum_congr rfl fun j _ => congrArg (_ • ·) ?_
    simp only [simpleBasis_apply,RingHom.comp_apply,hopfLinkCharacter_simple,
      ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq]
    change W.σ (S i j / D i) = S (π i) j / D (π i)
    rw [map_div₀,← mul_div_mul_left _ _ (W.nz z),q,dim]
    exact mul_div_mul_left _ _ (by split <;> simp)
  intro i
  by_cases a : A i = 0
  · rw [← ae,a]; simp
  have e := dim i
  rw [ite_eq_right a,one_mul] at e
  change _ = (A (π i) : ℂ) * (D z * W.σ (D (π i)))
  rw [ae,← e,map_mul,W.twice h,W.inverse,mul_inv_cancel_left₀ (W.nz z)]

theorem ordinary_twist {l : ℕ} {H : ℂ} (fixed : W.σ H = H)
    (eq : ∑ i : L, T i ^ l * ((A i : ℂ) * D i) = G * H) :
    ∑ i : L, T i ^ l * (A i : ℂ)^2 = 2*N*H := by
  obtain ⟨π,t,_,pair⟩ := W.twist_permutation h
  have e := congrArg W.σ W.swap
  simp only [map_add,map_mul,map_intCast] at e
  have fix : W.σ (W.σ x) = x := by linear_combination e - W.swap
  have fg : W.σ (W.σ G) = G := by
    simp only [h.pivotal_global,map_add,map_intCast,map_pow,fix]
  have moved : ∑ i : L, T i ^ l * ((A i : ℂ) * E i) = G * H := by
    rw [← Equiv.sum_comp π]
    have a := congrArg W.σ (congrArg W.σ eq)
    rw [map_mul W.σ (G),map_mul W.σ (W.σ G),fg] at a
    simp only [map_sum,map_mul,map_pow,map_intCast,W.twice h,t,fixed,pair] at a
    exact a
  have sc : (N : ℂ) * (2+m*x) = G := by
    rw [h.pivotal_global,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k]
    ring
  apply mul_left_cancel₀ (show (2+(m : ℂ)*x) ≠ 0 from
    (mul_ne_zero_iff.mp (sc.trans_ne (sphericalGlobalDimension_ne_zero p W.hs))).2)
  rw [mul_sum,show (2+(m : ℂ)*x)*(2*N*H) = G*H + G*H by rw [← sc]; ring,
    ← eq]
  nth_rw 2 [eq]
  rw [← moved,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [W.decomp_move h i,show D i = _ from decomp h p i]
  push_cast
  ring

local notation "J" => fun i : L => 2*B i-m*A i

/-- A twist moment which isolates the difference of the two exceptional rows.
The only invariance needed of the indicator values is on the ordinary part. -/
theorem twist_moments (l : ℕ) (v : I → ℂ)
    (fixed : ∀ j, j ≠ ρ → W.σ (v j) = v j)
    (eq : ∀ j, ∑ i : L, (coeff i j : ℂ) * T i ^ l * D i = G * v j) :
    let H := ∑ j ∈ univ.erase ρ, (n j : ℂ) * v j
    (∑ i : L, T i ^ l * (A i : ℂ)^2 = 2*N*H) ∧
    ∑ i : L, T i ^ l * (J i : ℂ)^2 = (4*v ρ - 2*m*H) * (x - W.σ x) := by
  intro H
  have fix : W.σ H = H := by
    unfold H
    rw [map_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [map_mul,map_intCast,fixed j (mem_erase.mp hj).1]
  have ord : ∑ i : L, T i ^ l * ((A i : ℂ) * D i) = G * H := by
    calc
      _ = ∑ i : L, ∑ j ∈ univ.erase ρ,
          (n j : ℂ) * ((coeff i j : ℂ) * T i ^ l * D i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [show A i = ∑ j ∈ univ.erase ρ, (coeff i j : ℤ) * n j from rfl]
        simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [sum_comm]
        simp_rw [← mul_sum,eq]
        unfold H
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
  have reg := W.ordinary_twist h fix ord
  refine ⟨reg,?_⟩
  have sc : (N : ℂ) * (2+m*x) = G := by
    rw [h.pivotal_global,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k]
    ring
  have root : x * (x - W.σ x) = G := by
    rw [mul_sub,W.prod,h.pivotal_global]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2
    (mul_ne_zero_iff.mp (root.trans_ne (sphericalGlobalDimension_ne_zero p W.hs))).1)
  calc
    _ = 4*x*(∑ i : L, (coeff i ρ : ℂ) * T i ^ l * D i) -
        4*(1+m*x)*(∑ i : L, T i ^ l * ((A i : ℂ)*D i)) +
        (2+m*x)^2*(∑ i : L, T i ^ l * (A i : ℂ)^2) := by
      simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [decomp h p i]
      push_cast
      ring
    _ = _ := by
      rw [eq,ord,reg]
      linear_combination -(4*v ρ-2*m*H)*x*root + 2*(2+m*x)*H*sc

theorem twist_second :
    let H := ∑ j ∈ univ.erase ρ, (n j : ℂ) * secondIndicator p j.rep
    (∑ i : L, T i ^ 2 * (A i : ℂ)^2 = 2*N*H) ∧
    ∑ i : L, T i ^ 2 * (J i : ℂ)^2 =
      (4*secondIndicator p ρ.rep - 2*m*H) * (x - W.σ x) := by
  apply W.twist_moments h 2 (fun j => secondIndicator p j.rep)
  · intro j _
    rcases secondIndicator_simple p j.rep with e|e|e <;> simp [e]
  intro j
  simpa only [ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] using
    second_moment p W.hs (r) (centerBraidingTwist_induced p) j

local notation "w" => fusionUnitClass (C:=C) ℂ

theorem twist_first :
    (∑ i : L, T i * (A i : ℂ)^2 = 2*N) ∧
    ∑ i : L, T i * (J i : ℂ)^2 = -2*m*(x - W.σ x) := by
  have hu : (w) ≠ ρ := by
    obtain ⟨U,b⟩ := h
    exact (b _).mp U.unit
  have e : fusionFPDim ℂ (w).rep = 1 :=
    (fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ)).trans (fusionFPDim_unit ℂ)
  rw [h.fusion_natural hu] at e
  have one : n (w) = 1 := by dsimp only; exact_mod_cast e
  let v : I → ℂ := fun i => if i = w then 1 else 0
  have H : ∑ j ∈ univ.erase ρ, (n j : ℂ) * v j = 1 := by
    rw [sum_eq_single_of_mem (w) (mem_erase.mpr ⟨hu,mem_univ _⟩)]
    · rw [one]; simp [v]
    intro j _ hj
    simp [v,hj]
  have q := W.twist_moments h 1 v (fun j _ => by unfold v; split <;> simp) (fun j => by
    simpa only [v,pow_one,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,mul_ite,mul_one,mul_zero]
      using first_moment p W.hs (r) (centerBraidingTwist_induced p) j)
  simp only [H,pow_one,mul_one,show v ρ = 0 from ite_eq_right hu.symm,
    mul_zero,zero_sub,neg_mul] at q ⊢
  exact q

theorem twist_weight :
    ∑ i : L, J i ^ 2 = 2*N*(m^2*N+4) := by
  calc
    _ = ∑ i : L, (m^2 * A i ^ 2 - 4*((m*A i-B i)*B i)) :=
      sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,W.ordinary_squares h,W.mixed_total h]
      ring

end Column
end Spectrum
end CatLib.IsNearIntegralAt
