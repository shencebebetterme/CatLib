/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:42:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.DoubleIndicatorKernel
public import CatLib.FusionCategory.Center.BraidedPairLevel
public import CatLib.Modular.RibbonModularRelation

/-! # The Hopf matrix on the positive and reverse braided lifts -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix CongruenceProjection
open scoped ComplexConjugate Classical MatrixGroups
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A] [RigidCategory A]
    [Abelian A] [Linear ℂ A] [MonoidalPreadditive A] [IsFusionCategory ℂ A] [Fintype (SimpleClass A)]
    [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))]
    (q : PivotalStructure A) (r : RibbonStructure A)
    (hc : ∀ X, r.θ.hom.app X ≫ (drinfeldIso X).hom = q.iso.hom.app X)
    (u : RibbonStructure (Center A)) (hu : CenterTwistInducedBy q u.toBraidingTwist)
local notation "L" => SimpleClass A
local notation "M" => SimpleClass (Center A)
local notation "t" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "Nf" => fusionMultiplicity ℂ

include hc in
omit [Fintype (SimpleClass A)] [IsFusionCategory ℂ (Center A)] [Fintype (SimpleClass (Center A))] in
/-- Compatibility of a ribbon twist with a pivot identifies the scalar dimensions. -/
theorem ribbonDimension_of_compatible_pivot (X : A) : ribbonTrace ℂ r X (𝟙 X) = pivotalDimension ℂ q X := by
  change quantumDimension ℂ (𝟙 X ≫ r.θ.hom.app X ≫ (drinfeldIso X).hom) = _
  rw [Category.id_comp,hc]
  rfl

include hc hu in
/-- The Hopf matrix of the center in the basis of paired braided lifts is
the tensor product of the Hopf matrix with its complex conjugate. -/
theorem braidedPair_sMatrix_of_equiv (e : L × L ≃ M)
    (rep : ∀ i j, (e (i,j)).rep ≅ braidedPairLift i.rep j.rep)
    (fus : ∀ a b c : L × L, Nf (e a).rep (e b).rep (e c).rep =
      Nf a.1.rep b.1.rep c.1.rep * Nf a.2.rep b.2.rep c.2.rep)
    (i j k l : L) : u.sMatrix ℂ (e (i,j)) (e (k,l)) =
      r.sMatrix ℂ i k * conj (r.sMatrix ℂ j l) := by
  let K (a b c : L) : ℂ := (Nf a.rep b.rep c.rep : ℂ) * t c * d c
  have dim (a b : L) : ribbonTrace ℂ u (e (a,b)).rep (𝟙 _) = d a * d b := by
    let iso := (Center.forget A).mapIso (rep a b)
    rw [centerDimension_eq_pivotalDimension q u hu]
    have h := congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=A)).symm (pivotalDimension_iso q iso)
    change pivotalDimension ℂ q (e (a,b)).rep.1 = pivotalDimension ℂ q (a.rep ⊗ b.rep) at h
    rw [h, pivotalDimension_tensor, ← ribbonDimension_of_compatible_pivot q r hc,
      ← ribbonDimension_of_compatible_pivot q r hc, ribbonTrace_id_eq_ribbonSimpleDimension,
      ribbonTrace_id_eq_ribbonSimpleDimension]
  have tw (a b : L) : twistScalar ℂ u (e (a,b)) = t a * (t b)⁻¹ := by
    let f := rep a b
    have nat := u.θ.hom.naturality f.hom
    change f.hom ≫ u.θ.hom.app (braidedPairLift a.rep b.rep) = u.θ.hom.app (e (a,b)).rep ≫ f.hom at nat
    rw [braidedPairLift_twist q r hc u hu,←twistScalar_smul_id ℂ u,Linear.comp_smul,Linear.smul_comp] at nat
    simp only [Functor.id_obj,Category.comp_id,Category.id_comp] at nat
    exact smul_left_injective ℂ (fun h => id_nonzero (e (a,b)).rep (by simpa [h] using f.hom_inv_id.symm)) nat.symm
  let tprod := (t i * (t j)⁻¹) * (t k * (t l)⁻¹)
  have nz (a : L) : t a ≠ 0 := (Vafa.twistUnit ℂ r a).ne_zero
  apply mul_left_cancel₀ (a:=tprod) (by dsimp [tprod]; exact mul_ne_zero (mul_ne_zero (nz _) (inv_ne_zero (nz _))) (mul_ne_zero (nz _) (inv_ne_zero (nz _))))
  calc
    tprod * u.sMatrix ℂ (e (i,j)) (e (k,l)) = ∑ ab : L × L,
        (Nf (e (i,j)).rep (e (k,l)).rep (e ab).rep : ℂ) * twistScalar ℂ u (e ab) *
        ribbonTrace ℂ u (e ab).rep (𝟙 _) := by
      dsimp only [tprod]
      rw [←tw,←tw,sMatrix_balancing_sum]
      exact (Equiv.sum_comp e _).symm
    _ = (∑ a, K i k a) * conj (∑ b, K j l b) := by
      rw [Fintype.sum_prod_type,map_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [fus,tw,dim,Nat.cast_mul]
      simp only [K, map_mul,map_natCast,ribbonSimpleDimension_real,
        ←Complex.inv_eq_conj (ribbonTwist_norm_one r _)]
      ring
    _ = tprod * (r.sMatrix ℂ i k * conj (r.sMatrix ℂ j l)) := by
      have balance (x y : L) : (∑ a, K x y a) = t x * t y * r.sMatrix ℂ x y := by
        simpa only [K, ribbonTrace_id_eq_ribbonSimpleDimension] using (sMatrix_balancing_sum r x y).symm
      rw [balance, balance]
      simp only [map_mul,←Complex.inv_eq_conj (ribbonTwist_norm_one r _)]
      dsimp only [tprod]
      ring


include hc hu in
/-- The Hopf entry of two simple braided pairs factors into the positive
entry and the conjugate entry for the reverse-braided factors. -/
theorem braidedPair_sMatrix (hs : q.IsSpherical) (sep : Function.Injective (hopfLinkCharacter r))
    (i j k l : L) : u.sMatrix ℂ (braidedPairLabel r sep (i,j)) (braidedPairLabel r sep (k,l)) =
      r.sMatrix ℂ i k * conj (r.sMatrix ℂ j l) :=
  braidedPair_sMatrix_of_equiv q r hc u hu (braidedPairEquiv r q hs sep u hu)
    (braidedPairLabelRepIso r sep) (braidedPairLabel_fusion r sep) i j k l

omit [Fintype (SimpleClass (Center A))] in
/-- A braided pair contributes exactly one coordinate in the simple basis. -/
theorem braidedPair_objectVector (sep : Function.Injective (hopfLinkCharacter r))
    (i j : L) :
    centerObjectVector (braidedPairLift i.rep j.rep) = basisVector (braidedPairLabel r sep (i,j)) := by
  classical
  ext b
  let k := braidedPairLabel r sep (i,j)
  let e : k.rep ≅ braidedPairLift i.rep j.rep := braidedPairLabelRepIso r sep i j
  change (Module.finrank ℂ (b.rep ⟶ braidedPairLift i.rep j.rep) : ℂ) = _
  rw [←(Linear.homCongr ℂ (Iso.refl b.rep) e).finrank_eq,simpleClass_hom_finrank]
  simp [basisVector,PiLp.single_apply,k]

section DoubleCenter
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (s : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p s.toBraidingTwist) (s₂ : RibbonStructure (Center (Center C)))
    (ht₂ : CenterTwistInducedBy (centerPivotal p) s₂.toBraidingTwist)
local notation "I" => SimpleClass (Center C)
local notation "D" => ∑ a : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep a)^2
local notation "P" => centerPivotal p
local notation "H" => centerPivotal_spherical hs
local notation "ρ" => centerModularRepresentation p hs s ht
local notation "R" => centerModularRepresentation P H s₂ ht₂
local notation "S₁" => centerNormalizedS p s
local notation "Q" => braidedPairVector (C:=Center C)

include ht₂ in
/-- In normalized coordinates the inversion operator on the double center
is the tensor product of inversion and inverse inversion. -/
theorem doubleCenter_braidedPair_S (i j : I) :
    R ModularGroup.S (centerObjectVector (braidedPairLift i.rep j.rep)) =
      Q (ρ ModularGroup.S (basisVector i)) (ρ ModularGroup.S⁻¹ (basisVector j)) := by
  classical
  let π := (centerHopfCharacter_bijective p hs s ht).1
  let F := braidedPairLabel s π
  have comp (X : Center C) : s.θ.hom.app X ≫ (drinfeldIso X).hom = (centerPivotal p).iso.hom.app X := by
    ext
    exact (congrArg ((s.θ.hom.app X).f ≫ ·) (centerDrinfeldIso_underlying X)).trans (ht X)
  have mass : (∑ a : I, pivotalDimension ℂ P a.rep ^ 2) = D ^ 2 := by
    refine Eq.trans (Finset.sum_congr rfl (fun a _ => congrArg (· ^ 2)
      (ribbonDimension_of_compatible_pivot P s comp a.rep).symm)) ?_
    exact center_ribbon_globalDimension_square p s ht (fun a =>
      congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs a.rep).symm)
  have entry (a b : I) : ρ ModularGroup.S (basisVector a) b = S₁ a b :=
    (exists_center_modular_representation p hs s ht).choose_spec.1 a b
  have inverse (a b : I) : ρ ModularGroup.S⁻¹ (basisVector a) b = conj (S₁ b a) := by
    let U := ρ ModularGroup.S
    have h := U.inner_map_map (basisVector b) (U.symm (basisVector a))
    rw [U.apply_symm_apply] at h
    rw [map_inv]
    change U.symm (basisVector a) b = _
    simp only [basisVector,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,map_one,one_mul] at h
    exact h.symm.trans (congrArg conj (entry b a))
  have vec (a b : I) := braidedPair_objectVector s π a b
  ext z
  obtain ⟨⟨k,l⟩,rfl⟩ := (braidedPairEquiv s P H π s₂ ht₂).surjective z
  change R ModularGroup.S (centerObjectVector (braidedPairLift i.rep j.rep)) (F (k,l)) = _
  have row₂ (a b : SimpleClass (Center (Center C))) : R ModularGroup.S (basisVector a) b =
      s₂.sMatrix ℂ a b / (∑ v : I, pivotalDimension ℂ P v.rep ^ 2) :=
    (exists_center_modular_representation P H s₂ ht₂).choose_spec.1 a b
  rw [vec,row₂]
  change s₂.sMatrix ℂ (braidedPairLabel s π (i,j)) (braidedPairLabel s π (k,l)) / _ =
    Q (ρ ModularGroup.S (basisVector i)) (ρ ModularGroup.S⁻¹ (basisVector j)) (F (k,l))
  rw [braidedPair_sMatrix P s comp s₂ ht₂ H π,mass]
  have realD : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have coeff (a b : I) : basisVector (F (a,b)) (F (k,l)) =
      (if a=k ∧ b=l then (1:ℂ) else 0) := by
    have key : F (k,l) = F (a,b) ↔ a=k ∧ b=l := by
      rw [(show Function.Injective F from braidedPairLabel_injective s π).eq_iff,Prod.mk.injEq]
      exact and_congr eq_comm eq_comm
    simp only [basisVector,PiLp.single_apply,key]
  have paired (x y : EuclideanSpace ℂ I) : Q x y (F (k,l)) = x k * y l := by
    change EuclideanSpace.projₗ (F (k,l)) (∑ a : I, ∑ b : I,
      (x a * y b) • centerObjectVector (braidedPairLift a.rep b.rep)) = _
    simp only [map_sum,map_smul,smul_eq_mul]
    change ∑ a : I, ∑ b : I, (x a*y b) * (centerObjectVector (braidedPairLift a.rep b.rep)) (F (k,l)) = _
    simp_rw [vec]
    change ∑ a : I, ∑ b : I, (x a*y b) * basisVector (F (a,b)) (F (k,l)) = _
    simp only [coeff]
    simp [mul_ite,ite_and]
  rw [paired,entry,inverse]
  change _ = s.sMatrix ℂ i k / D * conj (s.sMatrix ℂ l j / D)
  rw [map_div₀,realD,sMatrix_swap s l j,div_mul_div_comm,← sq]

omit [IsFusionCategory ℂ (Center (Center C))] [Fintype (SimpleClass (Center (Center C)))] in
/-- Invariance of the degree-one indicator functionals under the principal
congruence subgroup at the categorical twist level. -/
def CenterDegreeOneInvariance : Prop :=
  ∀ g ∈ CongruenceSubgroup.Gamma (ribbonTwistLevel s), ∀ (a : SimpleClass C) v,
    centerIndicator p s ht a.rep 0 0 (ρ g v) = centerIndicator p s ht a.rep 0 0 v

/-- To prove the full congruence kernel it suffices to prove degree-one
indicator invariance for this center and for its double center, each at its own twist level. -/
theorem centerCongruenceKernel_of_degreeOneInvariance
    (single : CenterDegreeOneInvariance p hs s ht)
    (double : CenterDegreeOneInvariance P H s₂ ht₂) : CenterCongruenceKernel p hs s ht := by
  have comp (X : Center C) : s.θ.hom.app X ≫ (drinfeldIso X).hom = (centerPivotal p).iso.hom.app X := by
    ext
    exact (congrArg ((s.θ.hom.app X).f ≫ ·) (centerDrinfeldIso_underlying X)).trans (ht X)
  have level := braidedPairTwistLevel s P comp (centerHopfCharacter_bijective p hs s ht).1 s₂ ht₂ H
  apply centerCongruenceKernel_of_doubleIndicators p hs s ht s₂ ht₂ single _ (doubleCenter_braidedPair_S p hs s ht s₂ ht₂)
  intro g hg
  exact double g (level.symm ▸ hg)

end DoubleCenter
end CatLib.FusionCenter
