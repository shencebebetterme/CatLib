/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:27:33 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.Rows
public import CatLib.FusionCategory.SmallGlobal.TwicePrime
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.NilpotentDimensions
public import CatLib.FusionCategory.Grading.TwoPrimeCentralizer
public import CatLib.FusionCategory.Braid.SmallDimension

/-! # The modular decomposition in dimension eight -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
  fusionProductCategory productBraiding
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
    (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (8:ℂ))
include hs dim

theorem fp_eight : fusionGlobalFPDim (C := C) ℂ = 8 := by
  exact_mod_cast (weak_eq P hs (eight P hs dim)).trans dim

/-- Yu, Theorem 4.6. A proper subcategory of dimension four already
exists before imposing nondegeneracy. -/
theorem not_simple_eight : ∃ S : ClosedSimpleClasses ℂ C,
    ClosedSimpleClasses.trivial ℂ < S ∧ S < ⊤ ∧ S.fpDim = 4 := by
  have val := fp_eight P hs dim
  obtain ⟨γ,h⟩ := FusionGrading.exists_prime_grading (C := C) Nat.prime_two
    (by decide : 3 ≠ 0) (by norm_num; exact val)
  have size := γ.faithful_iff_fpDim.mp h
  rw [val] at size
  simp only [Fintype.card_multiplicative,ZMod.card,Nat.cast_ofNat] at size
  have eq : γ.neutralClasses.fpDim = 4 := by linarith
  refine ⟨γ.neutralClasses,lt_of_le_of_ne (trivial_le _) ?_,lt_top_iff_ne_top.mpr ?_,eq⟩
  · intro e
    rw [← e,fpDim_trivial] at eq
    norm_num at eq
  intro e
  rw [e,fpDim_top,val] at eq
  norm_num at eq

theorem nonintegral_eight (ni : ¬ IsIntegralFusion (C := C) ℂ) (i : L)
    (notinv : ¬ IsTensorInvertible i.rep) : fusionFPDim ℂ i.rep ^ 2 = 2 := by
  have val := fp_eight P hs dim
  let S := integralClasses ℂ C
  have small : S.fpDim ≤ 4 := by
    have ne : S ≠ ⊤ := fun e => ni fun X => (integralClasses_iff ℂ X).mp
      (show S.property X by rw [e,property_top]; trivial)
    have h := S.two_le_fpIndex ne
    rw [fpIndex,val,le_div_iff₀ S.fpDim_pos] at h
    linarith
  have int : IsIntegralFusion (C := S.Category) ℂ := by
    intro X
    rw [S.fpDim_obj]
    exact (integralClasses_iff ℂ X.obj).mp X.property
  have pt : IsPointedTensorCategory (C := S.Category) := by
    rcases small.eq_or_lt with e|lt
    · let := SimpleClass.fintype ℂ S.Category
      exact FusionGrading.pointed_of_integral_prime_square Nat.prime_two
        (show S.fpDim = ((2^2:ℕ):ℝ) by norm_num; exact e) int
    exact int.pointed_of_small lt
  obtain ⟨n,h|h⟩ := two_power_simple_dimension ℂ (a := 3) (by norm_num; exact val) i
  · exact (notinv (S.pointed_iff_le_invertibles.mp pt (show S.mem i from ⟨n,by simpa⟩))).elim
  have pos := fusionFPDim_rep_pos ℂ i
  have u : fusionUnitClass ℂ ≠ i := by
    intro e
    apply notinv
    rw [← e]
    exact (invertibles ℂ C).unit
  have le := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({fusionUnitClass ℂ,i} : Finset L))
    (f := fun a => fusionFPDim ℂ a.rep ^ 2) (fun _ _ _ => sq_nonneg _)
  have total := fusionGlobalFPDim_numbering ℂ (Equiv.refl L)
  simp only [Equiv.refl_apply] at total
  rw [Finset.sum_pair u,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,
    ← total,val,h,mul_pow,Real.sq_sqrt (by norm_num)] at le
  have up : n ≤ 1 := by
    by_contra! hn
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have lo : n ≠ 0 := by intro a; simp [a] at h; linarith
  rw [h,show n = 1 by omega,Nat.cast_one,one_mul,Real.sq_sqrt (by norm_num)]

theorem eight_rules (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    HasGeneralizedTambaraYamagamiRules C := by
  apply generalizedTambaraYamagami_of_fpDim_sq_two ℂ
  · intro pt
    apply ni
    intro X
    apply (integralClasses_iff ℂ X).mp
    intro i _
    exact ⟨1,by rw [fusionFPDim_rep_of_invertible ℂ i (pt _ inferInstance),Int.cast_one]⟩
  intro X s n
  rw [← fusionFPDim_iso ℂ (SimpleClass.repOfIso X)]
  exact nonintegral_eight P hs dim ni (SimpleClass.of X) (fun h => n (h.of_iso (SimpleClass.repOfIso X)))

/-- Yu, Corollary 4.7. The nonpointed branch gives a modular pointed
factor of order two and its Ising centralizer with the inherited braiding. -/
theorem modular_eight (nd : IsMugerNondegenerate C) :
    IsPointedTensorCategory (C := C) ∨
      ∃ S : ClosedSimpleClasses ℂ C, S.fpDim = 2 ∧ IsPointedTensorCategory (C := S.Category) ∧
        IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
        S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
        Nonempty (LinearBraidedEquivalence ℂ
          (FusionProduct ℂ S.Category S.centralizer.Category) C) := by
  by_cases pt : IsPointedTensorCategory (C := C)
  · exact Or.inl pt
  have val := fp_eight P hs dim
  have ni : ¬ IsIntegralFusion (C := C) ℂ := by
    intro int
    obtain ⟨a,b,ha,hb,dv⟩ := CommonDivisor.composite_square nd int
      (N := 8) (by simpa) pt
    have le := Nat.le_of_dvd (by decide : 0 < 8) dv
    have u := Nat.mul_le_mul ha.two_le hb.two_le
    nlinarith
  obtain ⟨S,p,ns,nc,d,np,eq⟩ :=
    (HasGeneralizedTambaraYamagamiRules.iff_pointed_ising nd).mp (eight_rules P hs dim ni)
  have prod := S.fpDim_mul_centralizer_of_nondegenerate ns
  rw [d,val] at prod
  exact Or.inr ⟨S,by linarith,p,ns,nc,d,np,eq⟩

end CatLib.SmallGlobal
