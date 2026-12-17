/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:46:33 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignCharacterAtoms
public import CatLib.FusionCategory.Sphericalization.SignTwistMoments
public import CatLib.FusionCategory.Sphericalization.DimensionField

/-! # Ordinary and signed twist atoms from distinct Perron conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open SelfDualSphericalization IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- Every separating family of Perron conjugates gives forced central simples with
explicit twists and weights, even when the intrinsic dimension has
coinciding Galois conjugates. The two Boolean indices select translation
by the central sign and the signed character respectively. -/
theorem perron_twist_atoms {I : Type*} (τ : I → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ : ℂ))) :
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    ∃ a : Bool × (Bool × I) ↪ SimpleClass (Center (Cover sd)), ∀ t s i,
      centerWeight (coverPivotal sd) (a (t,s,i)) = (2 * τ i (if s then E else D))⁻¹ ^ 2 ∧
      twistScalar ℂ r (a (t,s,i)) = if t && s then -1 else 1 := by
  classical
  intro D E r
  let j := comparison sd
  let F := SphericalCover.forget (SphericalCover.fourthSquare j)
  obtain ⟨hl,hc⟩ := forgetExact sd
  let : Abelian (SphericalCover (SphericalCover.fourthSquare j)) := SphericalCover.coverAbelian j
  have : (SphericalCover.forget (SphericalCover.fourthSquare j)).PreservesMonomorphisms :=
    inferInstanceAs F.PreservesMonomorphisms
  obtain ⟨φ,positive⟩ := exists_positive_grothendieck_character (C := C)
  let ξ := Complex.ofRealHom.comp (ModularDimension.pullCharacter F φ)
  let ψ := pivotalCharacter (coverPivotal sd)
  let χ (w : Bool × I) := (τ w.2).toRingHom.comp (if w.1 then ψ else ξ)
  have ordinary (s : Bool) (i : SimpleClass C) :
      ξ (GrothendieckRing.of ((simpleClasses sd) (s,i)).rep) = (φ (GrothendieckRing.of i.rep) : ℂ) := by
    have eq (X : Cover sd) : ModularDimension.pullCharacter F φ (GrothendieckRing.of X) =
        φ (GrothendieckRing.of X.obj) := GrothendieckRing.lift_of ..
    apply congrArg Complex.ofReal
    exact (eq _).trans (congrArg φ (GrothendieckRing.of_iso (F.mapIso (SphericalCover.signedRepIso j s i))))
  have dim : codegree ψ = 2 * E := by simpa [ψ,codegree,E] using cover_dimension_eq_twice sd
  have fp : codegree ξ = 2 * D := by
    rw [codegree, ← (simpleClasses sd).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ordinary]
    rw [show D = (∑ i : SimpleClass C, (φ (GrothendieckRing.of i.rep) : ℂ)^2) by
      simp [D,ModularDimension.globalFPDim_of_character φ positive]]
    ring
  have val (s : Bool) (i : I) : codegree (χ (s,i)) = 2 * τ i (if s then E else D) := by
    have cg (c : GrothendieckRing (Cover sd) →+* ℂ) : codegree ((τ i).toRingHom.comp c) = τ i (codegree c) := by
      simp [codegree]
    cases s <;> simp only [χ,Bool.false_eq_true,ite_false,ite_true,cg,dim,fp,map_mul,map_ofNat]
  have sign (s : Bool) (i : I) : χ (s,i) (GrothendieckRing.of (signObject sd)) = if s then -1 else 1 := by
    cases s
    · rw [← GrothendieckRing.of_iso (negativeUnitRepIso sd)]
      change τ i (ξ _) = 1
      rw [ordinary,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
      simp
    · change τ i (pivotalCharacter _ _) = -1
      rw [pivotalCharacter_of,signObject_dimension,map_neg,map_one]
  have sep (w v : Bool × I) (ne : w ≠ v) : ∃ l : SimpleClass (Cover sd),
      χ w (GrothendieckRing.of l.rep) ≠ χ v (GrothendieckRing.of l.rep) := by
    by_contra! eq
    obtain ⟨s,i⟩ := w
    obtain ⟨t,k⟩ := v
    have z := eq ((simpleClasses sd) (true,fusionUnitClass ℂ))
    rw [GrothendieckRing.of_iso (negativeUnitRepIso sd),sign,sign] at z
    have st : s=t := by cases s <;> cases t <;> first | rfl | norm_num at z
    subst t
    apply ne
    apply congrArg (fun l : I => (s,l))
    apply distinct
    cases s
    · have same : codegree (χ (false,i)) = codegree (χ (false,k)) := Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) (eq l)
      simpa [val] using same
    · let L := signedDimensionField sd
      have same : (τ i).toAlgHom.comp L.val = (τ k).toAlgHom.comp L.val := by
        apply adjoin_algHom_ext ℚ
        rintro _ ⟨l,rfl⟩
        change τ i (positiveLiftDimension sd l) = τ k (positiveLiftDimension sd l)
        have h := eq ((simpleClasses sd) (false,l))
        change τ i (ψ _) = τ k (ψ _) at h
        simpa only [ψ,pivotalCharacter_of,dimension_signed_simple,Bool.false_eq_true,ite_false] using h
      exact DFunLike.congr_fun same ⟨D,perron_mem_signedDimensionField sd⟩
  have inj : Function.Injective χ := by
    intro x y eq
    by_contra ne
    obtain ⟨l,diff⟩ := sep x y ne
    exact diff (DFunLike.congr_fun eq _)
  obtain ⟨a,ha⟩ := partialCharacterTwistAtoms sd χ inj
  refine ⟨a,fun t s i => ?_⟩
  obtain ⟨w,z⟩ := ha t (s,i)
  refine ⟨w.trans (by rw [val]),?_⟩
  rw [z,sign]
  cases t <;> simp

/-- Separate lower bounds at the two signs, in every Galois conjugate
of the twist measure. No maximal-degree assumption is needed. -/
theorem perron_twist_mass {I : Type*} [Fintype I] (τ : I → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ : ℂ)))
    (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let m (d : ℂ) := ∑ i, (σ ((2 * τ i d)⁻¹ ^ 2)).re
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    2*m D + m E ≤ (∑ b, if σ (twistScalar ℂ r b)=1 then (σ (centerWeight p b)).re else 0) ∧
      m E ≤ ∑ b, if σ (twistScalar ℂ r b) = -1 then (σ (centerWeight p b)).re else 0 := by
  classical
  intro p r m D E
  obtain ⟨a,ha⟩ := perron_twist_atoms sd τ distinct
  let W b := (σ (centerWeight p b)).re
  let Z b := σ (twistScalar ℂ r b)
  have hw (t s i) : W (a (t,s,i)) = (σ ((2*τ i (if s then E else D))⁻¹^2)).re :=
    congrArg (fun y : ℂ => (σ y).re) (ha t s i).1
  have hz (t s i) : Z (a (t,s,i)) = if t && s then -1 else 1 := by
    change σ _ = _
    rw [(ha t s i).2]
    split <;> simp
  have subset (z : ℂ) :
      (∑ j, if Z (a j) = z then W (a j) else 0) ≤ ∑ b, if Z b = z then W b else 0 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map a))
      (f := fun b => if Z b=z then W b else 0) (fun b _ _ => by
        split <;> first | exact (centerMeasure_properties p (coverPivotal_spherical sd)).2.1 σ b |>.1 | exact le_rfl)
    simpa only [Finset.sum_map] using h
  have plus := subset 1
  have minus := subset (-1)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,hz,hw,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_false,ite_true] at plus minus
  constructor
  · change 2*m D + m E ≤ ∑ b, if Z b=1 then W b else 0
    dsimp only [m]
    norm_num at plus ⊢
    linarith only [plus]
  · change m E ≤ ∑ b, if Z b= -1 then W b else 0
    dsimp only [m]
    norm_num at minus ⊢
    exact minus

end CatLib.SelfDualSphericalization
