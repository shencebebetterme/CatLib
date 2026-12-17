/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:24:54 +08:00
-/
module

public import CatLib.FusionRing.Analysis.CharacterProducts
public import CatLib.Modular.CharacterProducts
public import CatLib.FusionCategory.Center.InducedCharactersExist
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.TensorCategory.Unitary.PseudoUnitary

/-! # Schur obstructions to braided categorification

For a pseudo-unitary braided fusion category, extend characters to the
center by forgetting the half-braiding. Multiply there and restrict along
`C ⥤ Z(C)`. The restricted Hopf characters need not be distinct, but
their weights are nonnegative. This works with a degenerate braiding.

Compare Liu, Palcoux and Wu, *Fusion bialgebras and Fourier analysis*,
§8. The proof here uses the modular center of a positive spherical category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FusionCenter.centerRigid Abelian.hasFiniteBiproducts

variable {C I A : Type*} [Category* C] [Ring A] {B : BasedRingData I A}

namespace Categorification
section
variable {k : Type*} [Field k] [IsAlgClosed k] [FusionCategory k C] (Q : Categorification B k C)

omit [IsAlgClosed k] in
include Q in
/-- A categorification with simple tensor unit identifies a basis vector with `1`. -/
theorem isUnital : B.IsUnital := by
  obtain ⟨i,hi⟩ := Q.indices.surjective (fusionUnitClass k)
  refine ⟨i,Q.ringEquiv.injective ?_⟩
  rw [Q.on_basis,hi,GrothendieckRing.of_iso (fusionUnitClassRepIso k),GrothendieckRing.of_unit,map_one]

/-- The integral basis has precisely the dimensions of the corresponding simples. -/
theorem fpDim_basis [Fintype I] (i : I) :
    B.fpDim (B.basis i) = fusionFPDim k (Q.indices i).rep := by
  let φ := Complex.ofRealHom.comp ((fusionFPCharacter (C := C) k).comp Q.ringEquiv.toRingHom)
  have val (j : I) : φ (B.basis j) = (fusionFPDim k (Q.indices j).rep : ℂ) := by
    change (fusionFPCharacter k (Q.ringEquiv _) : ℂ) = _
    rw [Q.on_basis,fusionFPCharacter_of]
  have hp (j : I) : ∃ a : ℝ, 0 ≤ a ∧ φ (B.basis j) = (a : ℂ) :=
    ⟨_,(fusionFPDim_rep_pos k _).le,val j⟩
  exact Complex.ofReal_injective ((B.eq_fpDim_of_nonnegative Q.isUnital
    (B.isTransitive_of_unital Q.isUnital) φ hp _).symm.trans (val i))

end
end Categorification

section Braided
variable [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "J" => SimpleClass (Center C)

/-- Normalized products of arbitrary characters are convex combinations
of characters, indexed by the simples of the center. -/
theorem braided_character_product (pu : IsPseudoUnitary C)
    (α β : GrothendieckRing C →+* ℂ) :
    ∃ (_ : Fintype J) (χ : J → GrothendieckRing C →+* ℂ) (w : J → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ ∀ i : L,
        α (GrothendieckRing.of i.rep) * β (GrothendieckRing.of i.rep) /
          (fusionFPDim ℂ i.rep : ℂ) = ∑ j, (w j : ℂ) * χ j (GrothendieckRing.of i.rep) := by
  obtain ⟨p,hs,h⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  let := FusionCategory.center ℂ C
  let := BraidedFusionCategory.ofExisting ℂ (Center C)
  let : Finite J := FiniteAbelianCategory.finite_simples (k := ℂ)
  let fin := Fintype.ofFinite J
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have pos : PositiveRibbon r := by
    intro i
    rw [← ribbonTrace_id_eq_ribbonSimpleDimension, centerDimension_eq_pivotalDimension p r ht,
      ← fpDim_center_underlying, pivotalDimension_sum_simples, fusionFPDim_sum_simples, Complex.ofReal_sum]
    simp only [p.dimension_eq_fpDim_of_positive h,Complex.ofReal_mul,Complex.ofReal_natCast]
  let U := ModularDimension.forgetRingHom (C := C)
  obtain ⟨a,b,mul⟩ := modular_character_product r pos (centerRibbon_isModular p hs) (α.comp U) (β.comp U)
  let F := Center.ofBraided C
  let : F.Additive := ⟨by intros; ext; rfl⟩
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := ℂ)) X
  obtain ⟨_,_⟩ := exact_of_all_projective F
  let χ (j : J) := ModularDimension.pullCharacter F (hopfLinkCharacter r j)
  refine ⟨fin,χ,fusionProbability ℂ a b,fusionProbability_nonneg ℂ a b,fusionProbability_sum ℂ a b,?_⟩
  intro i
  let : Simple ((Center.forget C).obj (F.obj i.rep)) := inferInstanceAs (Simple i.rep)
  let : Simple (F.obj i.rep) := (Center.forget C).simple_of_simple_obj _
  have e := SimpleClass.repOfIso (F.obj i.rep)
  have f := mul (SimpleClass.of (F.obj i.rep))
  dsimp only at f
  rw [GrothendieckRing.of_iso e,fusionFPDim_iso ℂ e,← fpDim_center_underlying] at f
  simp only [RingHom.comp_apply,U,ModularDimension.forgetRingHom_of] at f
  rw [show (F.obj i.rep).1 = i.rep from rfl] at f
  simp only [χ,ModularDimension.pullCharacter,GrothendieckRing.lift_of]
  exact f

variable [Fintype I] (Q : Categorification B ℂ C)

include Q in
/-- The character table obstruction for the input based ring of any
pseudo-unitary braided categorification. -/
theorem Categorification.schur_nonneg (pu : IsPseudoUnitary C) (α β γ : A →+* ℂ) :
    0 ≤ B.schurSum α β γ := by
  obtain ⟨fin,χ,w,nn,_,prod⟩ := braided_character_product pu
    (α.comp Q.ringEquiv.symm.toRingHom) (β.comp Q.ringEquiv.symm.toRingHom)
  refine B.schurSum_nonneg_of_expansion Q.isUnital α β
    (fun j => (χ j).comp Q.ringEquiv.toRingHom) w ?_ nn γ
  intro i
  have h := prod (Q.indices i)
  rw [← Q.on_basis,← Q.fpDim_basis] at h
  simpa only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] using h

include Q in
/-- Dual Schur positivity for the fusion bialgebra of a pseudo-unitary
braided categorification. No nondegeneracy hypothesis is needed. -/
theorem Categorification.dualSchur (pu : IsPseudoUnitary C) :
    B.HasDualSchur Q.isUnital := by
  let := fusionCategory_center ℂ C
  let : Finite J := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite J
  obtain ⟨p,_,_⟩ := IntrinsicSphericalization.positive_spherical_of_pseudoUnitary pu
  obtain ⟨χ,sep⟩ := InducedUnit.exists_full_character_family p
    (fun i j l => (Linear.homCongr ℂ (Iso.refl l.rep) (β_ i.rep j.rep)).finrank_eq)
  let ψ (i : I) := (χ (Q.indices i)).comp Q.ringEquiv.toRingHom
  have inj : Function.Injective ψ := by
    intro i j h
    apply Q.indices.injective
    by_contra ne
    obtain ⟨l,n⟩ := sep _ _ ne
    obtain ⟨x,e⟩ := Q.ringEquiv.surjective (GrothendieckRing.of l.rep)
    apply n
    rw [← e]
    exact DFunLike.congr_fun h x
  exact (B.dualSchur_iff Q.isUnital ψ inj).mpr fun _ _ _ => Q.schur_nonneg pu _ _ _

end Braided

variable [Fintype I]

/-- The Schur product criterion for unitary ribbon fusion categories. -/
theorem Categorification.unitary_dualSchur [M : UnitaryRibbonFusionCategory C]
    (Q : Categorification B ℂ C) :
    letI := M.toFusionCategory
    B.HasDualSchur Q.isUnital := by
  let := M.toFusionCategory
  let := BraidedFusionCategory.ofExisting ℂ C
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  exact Q.dualSchur (UnitaryRibbonFusionCategory.toPseudoUnitaryFusionCategory
    (C := C)).pseudoUnitary

/-- One failing triple rules out every unitary ribbon realization of the
input fusion ring, with any labeling of the simple objects. -/
theorem no_unitaryRibbon_categorification [M : UnitaryRibbonFusionCategory C]
    {α β γ : A →+* ℂ} (bad : ¬ 0 ≤ B.schurSum α β γ) :
    ¬ Nonempty (Categorification B ℂ C) := by
  rintro ⟨Q⟩
  let := M.toFusionCategory
  exact bad (B.schurSum_nonneg Q.isUnital Q.unitary_dualSchur α β γ)

end CatLib
