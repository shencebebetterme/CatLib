/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:38:05 +08:00
-/
module

public import CatLib.FusionCategory.Center.IndicatorGaloisCovariance
public import CatLib.FusionCategory.Center.ModularDescent
public import CatLib.FusionCategory.Indicators.GeneralizedGaloisTrace
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # Galois symmetry of twists from the induction formula for one winding -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix IntermediateField
open scoped ComplexConjugate Classical IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "S" => centerNormalizedS p r
local notation "t" => twistScalar ℂ r
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
include hs ht

/-- The winding-one formula is Ng–Schauenburg, Corollary 5.6, written with
positive double braiding for S and the inverse twist for a full rotation. -/
def CenterWindingOneFormula : Prop := ∀ (i : L) (V : C) (m : ℕ),
  generalizedIndicator p r ht i V m 1 =
    (Sᴴ *ᵥ (fun j : L => t j^(m+1) * (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ))) i

/-- Dong–Lin–Ng Lemma 4.2 follows from the winding-one induction formula.
The only higher multiplicity space used for a power a has degree a+1. -/
theorem centerSquaredTwistSymmetry_of_winding_one (formula : CenterWindingOneFormula p r ht) :
    CenterSquaredTwistSymmetry r := by
  intro σ i k char
  let := FusionCategory.ofExisting ℂ C
  let N := ribbonTwistLevel r
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  let ζ := Complex.exp (2*Real.pi*Complex.I/N)
  have prim : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  let u := prim.autToPow ℚ σ.toRatAlgEquiv
  let a := (u : ZMod N).val
  have power : σ ζ=ζ^a := (prim.autToPow_spec ℚ σ.toRatAlgEquiv).symm
  have period (j : L) : t j^N=1 := (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl N) j
  have powers (j : L) : σ (t j)=t j^a := by
    obtain ⟨v,_,hv⟩ := prim.eq_pow_of_pow_eq_one (period j)
    rw [←hv,map_pow,power,←pow_mul,←pow_mul,Nat.mul_comm]
  obtain ⟨π,ε,_,col,move⟩ := centerHopf_galois_permutation p hs r ht σ
  have label : π i = k := (centerHopfCharacter_bijective p hs r ht).1 ((move i).symm.trans char)
  let V := i.rep.1
  let n (j : L) := Module.finrank ℂ (j.rep.1 ⟶ V)
  have nonzero : (𝟙 i.rep.1) ≠ 0 := by
    intro z; apply id_nonzero i.rep; ext; exact z
  have nz : n i ≠ 0 := by
    let : Nontrivial (i.rep.1 ⟶ V) := ⟨𝟙 _,0,nonzero⟩
    exact Module.finrank_pos.ne'
  have base (j : L) : (Sᴴ *ᵥ fun h => t h * (n h : ℂ)) j = (t j)⁻¹ * n j := by
    simpa only [n,Nat.zero_add,pow_one,mul_comm] using
      ((formula j V 0).symm.trans (generalizedIndicator_degree_one p r ht j V 1))
  have conjS (j l : L) : conj (Sᴴ j l) = S j l := by
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_conj]
    exact congrArg (· / D) (sMatrix_swap r l j)
  have inverse (j : L) : generalizedIndicator p r ht j V a (-1) =
      (S *ᵥ (fun l => (t l)⁻¹^(a+1) * (n l : ℂ))) j := by
    rw [←generalizedIndicator_conj_one p r ht j V a (period j),formula]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,map_pow,map_natCast,conjS,
      ←Complex.inv_eq_conj (ribbonTwist_norm_one r _),n]
  have tr (j : L) : σ ((S *ᵥ (fun l => (t l)⁻¹^(a+1) * (n l : ℂ))) j) =
      t j * (Sᴴ *ᵥ (fun l => t l^(a+1) * (n l : ℂ))) j := by
    let K := ℚ⟮ζ⟯
    have mem (b : L) : t b ∈ K := by
      obtain ⟨v,_,hv⟩ := prim.eq_pow_of_pow_eq_one (period b)
      exact hv ▸ K.pow_mem (mem_adjoin_simple_self ℚ ζ) v
    have inside : generalizedIndicator p r ht j V a (-1) ∈ K := by
      rw [inverse]
      apply K.sum_mem
      intro b _
      exact K.mul_mem (normalized_sMatrix_mem_twistLevelField p hs r ht period prim j b)
        (K.mul_mem (K.toSubalgebra.pow_mem (K.inv_mem (mem b)) (a+1:ℕ)) (K.natCast_mem _))
    have cop : ((a+1)*N).Coprime a := Nat.Coprime.mul_left (by simp) (ZMod.val_coe_unit_coprime u).symm
    have g := generalizedIndicator_galois_inverse_one p r ht j V a (period j) cop prim σ.toRatAlgEquiv power inside
    rw [←inverse,←formula]
    change σ.toRatAlgEquiv (generalizedIndicator p r ht j V a (-1)) = _
    rw [g]
    have full := generalizedIndicator_add_degree p r ht j V a (-(a:ℤ))
    rw [show ((a+1:ℕ):ℤ) + -(a:ℤ) = 1 by omega] at full
    rw [full,←mul_assoc,mul_inv_cancel₀ (centerTwistScalar_ne_zero r j),one_mul]
  have sqr := center_twist_square_of_winding_one p hs r ht col powers n base tr i nz
  rw [←label,sqr,powers,map_pow,powers,←pow_mul,pow_two]

end CatLib.FusionCenter
