module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignCharacterAtoms
public import CatLib.Classification.RankFour.QuarticSpectra

/-! # Labeled ordinary and signed atoms for the quartic twist measure -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open SelfDualSphericalization IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

/-- For quartic Perron dimension the sixteen forced central simples have
explicit twists and weights, even when the intrinsic dimension has
coinciding Galois conjugates. The two Boolean indices select translation
by the central sign and the signed character respectively. -/
theorem quartic_twist_atoms (e : Fin 4 ≃ SimpleClass C) (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ))
    (distinct : Function.Injective (fun i => τ i (fusionGlobalFPDim (C := C) ℂ : ℂ))) :
    let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let E := signedSquaredDimension sd
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    ∃ a : Bool × (Bool × Fin 4) ↪ SimpleClass (Center (Cover sd)), ∀ t s i,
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
  let χ (w : Bool × Fin 4) := (τ w.2).toRingHom.comp (if w.1 then ψ else ξ)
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
  have val (s : Bool) (i : Fin 4) : codegree (χ (s,i)) = 2 * τ i (if s then E else D) := by
    have cg (c : GrothendieckRing (Cover sd) →+* ℂ) : codegree ((τ i).toRingHom.comp c) = τ i (codegree c) := by
      simp [codegree]
    cases s <;> simp only [χ,Bool.false_eq_true,ite_false,ite_true,cg,dim,fp,map_mul,map_ofNat]
  have sign (s : Bool) (i : Fin 4) : χ (s,i) (GrothendieckRing.of (signObject sd)) = if s then -1 else 1 := by
    cases s
    · rw [← GrothendieckRing.of_iso (RankThree.negativeUnitRepIso sd)]
      change τ i (ξ _) = 1
      rw [ordinary,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
      simp
    · change τ i (pivotalCharacter _ _) = -1
      rw [pivotalCharacter_of,signObject_dimension,map_neg,map_one]
  have sep (w v : Bool × Fin 4) (ne : w ≠ v) : ∃ l : SimpleClass (Cover sd),
      χ w (GrothendieckRing.of l.rep) ≠ χ v (GrothendieckRing.of l.rep) := by
    by_contra! eq
    obtain ⟨s,i⟩ := w
    obtain ⟨t,k⟩ := v
    have z := eq ((simpleClasses sd) (true,fusionUnitClass ℂ))
    rw [GrothendieckRing.of_iso (RankThree.negativeUnitRepIso sd),sign,sign] at z
    have st : s=t := by cases s <;> cases t <;> first | rfl | norm_num at z
    subst t
    apply ne
    apply congrArg (fun l : Fin 4 => (s,l))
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
  have card := Fintype.card_congr ((Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd))
  obtain ⟨a,ha⟩ := characterTwistAtoms sd χ card sep
  refine ⟨a,fun t s i => ?_⟩
  obtain ⟨w,z⟩ := ha t (s,i)
  refine ⟨w.trans (by rw [val]),?_⟩
  rw [z,sign]
  cases t <;> simp

end CatLib.RankFour
