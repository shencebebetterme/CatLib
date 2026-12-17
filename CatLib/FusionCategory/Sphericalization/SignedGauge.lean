/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:56:45 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.LiftFieldMembership
public import CatLib.FusionCategory.Sphericalization.Descent

/-! # Spherical descent from a re-signed fusion table -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
open CatLib.SelfDualSphericalization (signInt)
namespace CatLib.IntrinsicSphericalization
open BalancedCover
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem pureEigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (h : Function.Involutive T) (z : ℤ) (hz : z = 1 ∨ z = -1)
    (he : z * ((Module.finrank ℂ (T.eigenspace 1) : ℤ) - Module.finrank ℂ (T.eigenspace (-1))) =
      Module.finrank ℂ V) (f : V) : T f = (z : ℂ) • f := by
  have sum := Submodule.finrank_add_eq_of_isCompl (signed_eigenspaces_isCompl T h)
  rcases hz with rfl | rfl
  · have eq : Module.finrank ℂ (T.eigenspace 1) = Module.finrank ℂ V := by omega
    have mem : f ∈ T.eigenspace 1 := (Submodule.eq_top_of_finrank_eq eq) ▸ Submodule.mem_top
    simpa only [Int.cast_one] using Module.End.mem_eigenspace_iff.mp mem
  · have eq : Module.finrank ℂ (T.eigenspace (-1)) = Module.finrank ℂ V := by omega
    have mem : f ∈ T.eigenspace (-1) := (Submodule.eq_top_of_finrank_eq eq) ▸ Submodule.mem_top
    simpa only [Int.cast_neg,Int.cast_one] using Module.End.mem_eigenspace_iff.mp mem

/-- If re-signing the canonical basis makes every signed coefficient equal to
the underlying fusion coefficient, the original category admits a spherical
structure. The input involves only integer coefficients of the canonical cover. -/
theorem spherical_of_resigned (b : SimpleClass C → Bool)
    (agree : ∀ i j l : SimpleClass C, (signInt (b i) * signInt (b j) * signInt (b l)) *
      signedCoefficient C i j l = fusionMultiplicity ℂ i.rep j.rep l.rep) :
    AdmitsSphericalStructure C := by
  let s (i : SimpleClass C) := lift C i.rep
  let r (i : SimpleClass C) := signInt (b i)
  let v (i : SimpleClass C) := if b i then (s i).opposite else s i
  have comp (i : SimpleClass C) : (v i).1.hom = (r i : ℂ) • (s i).1.hom := by
    cases hi : b i <;> simp [v,r,hi,signInt]
  have square (i : SimpleClass C) : (r i : ℂ) ^ 2 = 1 := by cases hi : b i <;> norm_num [r,signInt,hi]
  obtain ⟨p, hp, _⟩ := pivotal_of_simple_tensor_channels _ v (fun i j l f => by
    let t := (s i).tensor (fourthDual_monoidal (C := C)) (s j)
    let z := r i * r j * r l
    have hz : z = 1 ∨ z = -1 := by
      cases hi : b i <;> cases hj : b j <;> cases hl : b l <;> simp [z,r,signInt,hi,hj,hl]
    have eig := pureEigen (channelOperator (s l) t) (channelOperator_involutive _ _) z hz (agree i j l) f
    have base : (s l).1.hom ≫ (doubleDual C).map f = (z : ℂ) • (f ≫ t.1.hom) := by
      simpa [channelOperator, Linear.smul_comp, Category.assoc] using (eig =≫ t.1.hom)
    have tensorEq : (((r i : ℂ) • (s i).1.hom) ⊗ₘ ((r j : ℂ) • (s j).1.hom)) =
        ((r i : ℂ) * (r j : ℂ)) • ((s i).1.hom ⊗ₘ (s j).1.hom) := by
      simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm]
    rw [comp, comp, comp, tensorEq, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, base, smul_smul]
    change ((r i : ℂ) * r j) • (f ≫ t.1.hom) = ((r l : ℂ) * (z : ℂ)) • (f ≫ t.1.hom)
    apply congrArg (· • (f ≫ t.1.hom))
    dsimp [z]
    push_cast
    linear_combination -(r i : ℂ) * (r j : ℂ) * square l)
  have value (i : SimpleClass C) : pivotalDimension ℂ p i.rep = (r i : ℂ) * simpleDimension C i := by
    change quantumDimension ℂ (p.iso.hom.app i.rep) = _
    rw [hp,comp]
    exact map_smul (quantumDimensionLinear ℂ _) _ _
  have real (i : SimpleClass C) : star (pivotalDimension ℂ p i.rep) = pivotalDimension ℂ p i.rep := by
    obtain ⟨y,_,hy⟩ := positive_rep i
    change simpleDimension C i = (y : ℂ) at hy
    rw [value,hy]; simp
  have iso {U V : C} (m : U ≅ V) : pivotalDimension ℂ p U = pivotalDimension ℂ p V :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (pivotalDimension_iso p m)
  have simpleCase (S : C) [Simple S] : pivotalDimension ℂ p S = pivotalDimension ℂ p (Sᘁ : C) := by
    let i := SimpleClass.of S
    let u : i.rep ≅ S := SimpleClass.repOfIso _
    let d : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
    exact (iso u).symm.trans (((real i).symm.trans (pivotalDimension_dual_conj p i).symm).trans
      (iso (d ≪≫ (dualIso u).symm)))
  refine ⟨p, fun X => ?_⟩
  obtain ⟨n,V,hV,⟨m⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) X
  let (i : Fin n) : Simple (V i) := hV i
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective
  change pivotalDimension ℂ p X = pivotalDimension ℂ p (Xᘁ : C)
  rw [iso m, iso ((dualIso m).symm ≪≫ rightDualBiproductIso V), pivotalDimension_biproduct, pivotalDimension_biproduct]
  exact Finset.sum_congr rfl fun i _ => simpleCase (V i)


/-- A real signed character can attain the ordinary global Perron dimension
only if its signs give a spherical section of the cover. -/
theorem signed_global_lt (none : ¬AdmitsSphericalStructure C)
    (a : SimpleClass C → ℝ) (unit : a (fusionUnitClass ℂ) = 1)
    (prod : ∀ i j, a i*a j = ∑ k, (signedCoefficient C i j k : ℝ)*a k) :
    ∑ i, a i^2 < fusionGlobalFPDim (C := C) ℂ := by
  classical
  obtain ⟨χ,χpos⟩ := exists_positive_grothendieck_character (C := C)
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  have mult (i j) : d i*d j = ∑ k, (N i j k : ℝ)*d k := by
    dsimp [d,N]
    rw [← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  have bound (i j k) := (signedCoefficient_bounds C i j k).1
  have estimate (i) : |a i| ≤ d i := by
    have val := SignedDimension.norm_le N (signedCoefficient C) d bound χpos mult (fun k => (a k : ℂ))
      ⟨fusionUnitClass ℂ,by simp [unit]⟩ (fun i j => by exact_mod_cast prod i j) i
    simpa using val
  have gaps (i) : 0 ≤ d i^2-a i^2 := by
    have eq := mul_self_le_mul_self (abs_nonneg (a i)) (estimate i)
    nlinarith only [eq, sq_abs (a i)]
  rw [ModularDimension.globalFPDim_of_character χ χpos]
  change ∑ i, a i^2 < ∑ i, d i^2
  by_contra! no
  have zero : ∑ i, (d i^2-a i^2) = 0 := by
    have h := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => gaps i)
    rw [Finset.sum_sub_distrib] at h ⊢
    linarith only [h,no]
  have sat (i) : |a i| = d i := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gaps i)).mp zero i (Finset.mem_univ _)
    exact le_antisymm (estimate i) (by nlinarith only [hi,sq_abs (a i),abs_nonneg (a i),χpos i])
  obtain ⟨b,hb⟩ := SignedDimension.resign_of_abs_eq N (signedCoefficient C) d bound χpos mult a sat prod
  exact none (spherical_of_resigned C b hb)

end CatLib.IntrinsicSphericalization
