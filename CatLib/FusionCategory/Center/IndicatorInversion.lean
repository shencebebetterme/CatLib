/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:58:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.PrimitiveIndicatorInversion
public import CatLib.FusionCategory.Indicators.AnnularIndicatorReciprocity

/-! # Inversion on indicator functionals from the two annular cuts -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix ModularGroup CongruenceProjection
open scoped Classical ComplexConjugate MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "I" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i)^2
local notation "H" => centerNormalizedS p r
local notation "ρ" => centerModularRepresentation p hs r ht
local notation "ν" => generalizedIndicator p r ht

/-- Inversion exchanges the positive degree and winding, and reverses the
new winding. The two annular cuts give the formula in one half-plane, and
unitarity extends it to every pair of positive indices. -/
theorem centerIndicator_positive_inversion (Y : C) (a b : ℕ) (v : EuclideanSpace ℂ I) :
    centerIndicator p r ht Y a ((b+1:ℕ):ℤ) (ρ S v) =
      centerIndicator p r ht Y b (-((a+1:ℕ):ℤ)) v := by
  classical
  let pos (m n : ℕ) (j : I) := ν j Y m ((n+1:ℕ):ℤ)
  let neg (m n : ℕ) (j : I) := ν j Y m (-((n+1:ℕ):ℤ))
  have pos' (m n : ℕ) (j : I) : conj (pos m n j) = neg m n j := indicator_conj_winding p r ht j Y m _
  have neg' (m n : ℕ) (j : I) : conj (neg m n j) = pos m n j := by
    rw [←pos',Complex.conj_conj]
  have conjH (i j : I) : conj (H (fusionDualClass ℂ i) j) = H i j := by
    change conj (r.sMatrix ℂ (fusionDualClass ℂ i) j / D) = r.sMatrix ℂ i j / D
    simp only [sMatrix_dual_left,map_div₀,Complex.conj_conj,map_sum,map_pow,sphericalDimension_real p hs]
  have lower (m n : ℕ) (le : m≤n) : H *ᵥ pos m n = neg n m := by
    funext i
    have h := congrArg conj (annular_indicator_reciprocity_of_le p hs r ht Y m n le (fusionDualClass ℂ i))
    change conj (∑ j : I, H (fusionDualClass ℂ i) j * neg m n j) = conj (pos n m (fusionDualClass ℂ (fusionDualClass ℂ i))) at h
    simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,conjH,neg',pos',fusionDualClass_involutive ℂ i] using h
  have all : H *ᵥ pos a b = neg b a := by
    rcases le_total a b with le | le
    · exact lower _ _ le
    have inv : Hᴴ *ᵥ neg b a = pos a b := by
      funext i
      have eq := congrArg conj (congrFun (lower b a le) i)
      have sym (j : I) : conj (H i j) = Hᴴ i j :=
        congrArg conj (congrArg (· / D) (sMatrix_swap r i j))
      simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,sym,pos',neg'] using eq
    rw [←inv,Matrix.mulVec_mulVec,mul_eq_one_comm.mpr (centerNormalizedS_unitary p hs r ht),Matrix.one_mulVec]
  let F := centerIndicatorLinear p r ht Y a ((b+1:ℕ):ℤ)
  have basis (i : I) : F (ρ S (basisVector i)) = neg b a i := by
    change ∑ j : I, (ρ S (basisVector i)) j * pos a b j = _
    have row (j : I) : ρ S (basisVector i) j = H i j :=
      (exists_center_modular_representation p hs r ht).choose_spec.1 i j
    simpa only [row,Matrix.mulVec,dotProduct] using congrFun all i
  have exp : ∑ i : I, v i • basisVector i = v :=
    by simpa [basisVector] using (EuclideanSpace.basisFun I ℂ).sum_repr v
  change F (ρ S v) = ∑ i : I, v i * neg b a i
  conv_lhs => rw [←exp,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,basis,smul_eq_mul]

/-- Every complex spherical center satisfies the positive primitive inversion
identity used to construct its principal congruence kernel. -/
theorem centerPrimitiveInversion : CenterPrimitiveInversion p hs r ht :=
  fun Y a b _ v => centerIndicator_positive_inversion p hs r ht Y a b v

end CatLib.FusionCenter
