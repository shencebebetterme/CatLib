module

public import CatLib.Modular.HopfSeparation
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.FusionCategory.Center.RibbonCenter

/-! # Multiplicative central charge of a complex modular category

We use the positive Gauss sum `τ⁺(C) = ∑ i, θᵢ dᵢ²`. The paired simple objects
in `Z(C)` have dimensions `dᵢ dⱼ` and twists `θᵢ / θⱼ`. The center formula
then proves `|τ⁺(C)|² = ∑ i, dᵢ²`, so normalization has no choice of sign.
See Davydov, Müger, Nikshych and Ostrik, §5.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

section Ribbon
variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
  [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A]
  [Fintype (SimpleClass A)] (r : RibbonStructure A)
local notation "L" => SimpleClass A
local notation "g" => ribbonGaussSum r
local notation "d" => ribbonSimpleDimension r

/-- Multiplicative central charge `ξ(C) = τ⁺(C) / |τ⁺(C)|`.
For a modular category the denominator is the positive square root of its global dimension. -/
def multiplicativeCentralCharge : ℂ := g / (‖g‖ : ℂ)

omit [Fintype L] in
theorem simpleDimension_pivotal (i : L) :
    d i = pivotalDimension ℂ r.toBraidingTwist.toPivotal i.rep := by
  change quantumDimension ℂ (𝟙 i.rep ≫ r.θ.hom.app i.rep ≫ (drinfeldIso i.rep).hom) = _
  rw [Category.id_comp]
  rfl

/-- The center Gauss sum computes the squared absolute value of the Gauss sum
of a modular category, including categories without positive simple dimensions. -/
theorem gaussSum_mul_conj (hm : r.IsModular ℂ) :
    g * conj g = ∑ i : L, (d i)^2 := by
  let := fusionCategory_center ℂ A
  let : Finite (SimpleClass (Center A)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center A))
  let p := r.toBraidingTwist.toPivotal
  let hs := r.isSpherical
  let u := ribbonCenterOfSpherical ℂ p hs
  let hu : CenterTwistInducedBy p u.toBraidingTwist := centerBraidingTwist_induced p
  have compat (X : A) : r.θ.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X := rfl
  let sep := hopfLinkCharacter_injective_of_isModular r hm
  let e := braidedPairEquiv r p hs sep u hu
  have dim (i j : L) : ribbonSimpleDimension u (braidedPairLabel r sep (i,j)) = d i * d j := by
    let iso := (Center.forget A).mapIso (braidedPairLabelRepIso r sep i j)
    rw [ribbonSimpleDimension, centerDimension_eq_pivotalDimension p u hu]
    have h := congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := A)).symm (pivotalDimension_iso p iso)
    change pivotalDimension ℂ p (braidedPairLabel r sep (i,j)).rep.1 =
      pivotalDimension ℂ p (i.rep ⊗ j.rep) at h
    rw [h,pivotalDimension_tensor,simpleDimension_pivotal,simpleDimension_pivotal]
  calc
    _ = ribbonGaussSum u := by
      unfold ribbonGaussSum
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [e]
      rw [braidedPairEquiv_apply, braidedPairLabel_twist r p compat sep u hu, dim,
        map_mul, map_pow, ribbonSimpleDimension_real, ← Complex.inv_eq_conj (ribbonTwist_norm_one r j)]
      ring
    _ = _ := by
      rw [centerGaussSum_eq_dimension p hs u hu]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x : ℂ => x^2) (simpleDimension_pivotal r i).symm

/-- The Gauss sum of a modular category is nonzero. -/
theorem gaussSum_ne_zero (hm : r.IsModular ℂ) : g ≠ 0 := by
  intro hz
  have h := gaussSum_mul_conj r hm
  rw [hz,zero_mul] at h
  simp_rw [simpleDimension_pivotal] at h
  exact sphericalGlobalDimension_ne_zero _ r.isSpherical h.symm

/-- The positive square root is `|τ⁺(C)| = √(∑ i, |dᵢ|²)`. -/
theorem gaussSum_norm (hm : r.IsModular ℂ) :
    ‖g‖ = Real.sqrt (∑ i : L, ‖d i‖^2) := by
  have h : ‖g‖^2 = ∑ i : L, ‖d i‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
      ribbonSimpleDimension_real,←sq]
    rw [mul_comm,gaussSum_mul_conj r hm]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The usual formula `ξ(C) = (∑ i, θᵢ dᵢ²) / √(∑ i, |dᵢ|²)`. -/
theorem multiplicativeCentralCharge_eq (hm : r.IsModular ℂ) :
    multiplicativeCentralCharge r =
      (∑ i : L, twistScalar ℂ r i * d i ^ 2) / (Real.sqrt (∑ i : L, ‖d i‖ ^ 2) : ℂ) := by
  rw [multiplicativeCentralCharge, gaussSum_norm r hm]
  rfl

/-- Central charge lies on the unit circle. -/
theorem multiplicativeCentralCharge_norm (hm : r.IsModular ℂ) :
    ‖multiplicativeCentralCharge r‖ = 1 := by
  rw [multiplicativeCentralCharge,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (gaussSum_ne_zero r hm))

end Ribbon
section Center
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)

include hs ht in
/-- Every spherical center has central charge one for its induced twist. -/
theorem center_centralCharge : multiplicativeCentralCharge r = 1 := by
  let d (i : SimpleClass C) := pivotalDimension ℂ p i.rep
  have nz := sphericalGlobalDimension_ne_zero p hs
  have h : ribbonGaussSum r = ((∑ i : SimpleClass C, ‖d i‖^2 : ℝ) : ℂ) := by
    rw [centerGaussSum_eq_dimension p hs r ht,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    dsimp [d]
    rw [sphericalDimension_real p hs, sq]
  have pos : 0 ≤ ∑ i : SimpleClass C, ‖d i‖^2 := by positivity
  have ne : ribbonGaussSum r ≠ 0 := (centerGaussSum_eq_dimension p hs r ht).symm ▸ nz
  rw [multiplicativeCentralCharge, h, Complex.norm_real, Real.norm_of_nonneg pos]
  exact div_self (h ▸ ne)

end Center

end CatLib.FusionCenter
