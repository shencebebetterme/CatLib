/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:30:51 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.TransferPairing
public import CatLib.FusionRing.Analysis.VectorStates
public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing

/-! # Positive rows are matrix coefficients of unitary central objects

The induced tensor unit carries the regular representation on its space
of functionals. Its counit is a separating vector. After unitarisation
this gives all positive rows, including in the noncommutative case.
-/

@[expose] public section
noncomputable section
namespace CatLib.Categorification
open CategoryTheory Category MonoidalCategory FusionCenter CatLib.Unitary InducedUnit
open scoped TensorProduct ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C I A : Type*} [Category* C] [UnitaryFusionCategory C]
  [Fintype (SimpleClass C)] [Fintype I] [Ring A] {B : BasedRingData I A}
  (Q : Categorification B ℂ C) (p : PivotalStructure C)
  (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "K" => ℂ ⊗[ℤ] A
local notation "b" => B.basis.baseChange ℂ
local notation "U" => centralInductionObj ℂ (𝟙_ C)

omit [Fintype I] in
def functionalAction (Z : Center C) : K →ₐ[ℂ] Module.End ℂ (Z.1 ⟶ 𝟙_ C) :=
  (LinearEquiv.conjAlgEquiv ℂ (functionalEquiv Z)).toAlgHom.comp
    (AlgHom.liftEquiv ℤ ℂ _ _ ((transferRepresentation p Z).comp Q.ringEquiv.toRingHom).toIntAlgHom)

omit [Fintype I] in
theorem functionalAction_basis (Z : Center C) (i : I) (f : Z.1 ⟶ 𝟙_ C) :
    Q.functionalAction p Z (b i) f = transfer p (Q.indices i).rep Z f := by
  simp only [functionalAction,Module.Basis.baseChange_apply,AlgHom.comp_apply,AlgHom.liftEquiv_tmul,
    one_smul,AlgEquiv.coe_toAlgHom,LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe]
  change functionalEquiv Z (transferRepresentation p Z (Q.ringEquiv (B.basis i))
    ((functionalEquiv Z).symm f)) = _
  rw [Q.on_basis,transferRepresentation_of,functionalEquiv_transfer,LinearEquiv.apply_symm_apply]

include hp in
omit [Fintype I] in
theorem functionalAction_adjoint {Z : Center C} (h : IsUnitaryCenter Z) (i : I)
    (u v : Z.1 ⟶ 𝟙_ C) :
    functionalInner u (Q.functionalAction p Z (b (B.dual i)) v) =
      functionalInner (Q.functionalAction p Z (b i) u) v := by
  let X := (Q.indices i).rep
  let := simple_rightDual ℂ X
  let e : (Q.indices (B.dual i)).rep ≅ (Xᘁ : C) := by
    let := AdmitsMultitensor.ofExisting ℂ C
    rw [Q.indices_dualClass ℂ, SimpleClass.dual_eq_fusionDualClass]
    exact fusionDualClassRepIso ℂ _
  have dim : pivotalDimension ℂ p (Xᘁ : C) = (fusionFPDim ℂ X : ℂ) := by
    rw [← CharacterProjector.pivotalCharacter_of, ← GrothendieckRing.of_iso e,
      CharacterProjector.pivotalCharacter_of,hp,fusionFPDim_iso ℂ e]
    exact congrArg Complex.ofReal (fusionFPDim_dual_rep ℂ (Q.indices i))
  rw [functionalAction_basis,functionalAction_basis,transfer_iso p e]
  exact transfer_adjoint p h X (hp _) dim u v

theorem separating_functional {Z : Center C} (e : Z ≅ U) {x : K}
    (h : Q.functionalAction p Z x (functionalEquiv Z e.hom) = 0) : x = 0 := by
  let L := (b).equiv (transferBasis p) Q.indices
  have eq : Q.functionalAction p Z x (functionalEquiv Z e.hom) =
      functionalEquiv Z (e.hom ≫ L x) := by
    have t (i : I) : Q.functionalAction p Z (b i) (functionalEquiv Z e.hom) =
        functionalEquiv Z (e.hom ≫ L (b i)) := by
      rw [functionalAction_basis,← functionalEquiv_transfer]
      simp only [L,Module.Basis.equiv_apply,transferBasis_apply]
    rw [← (b).sum_repr x]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,t,
      Preadditive.comp_sum,Linear.comp_smul]
  rw [eq] at h
  exact L.injective (by
    rw [map_zero]
    apply (cancel_epi e.hom).mp
    rw [Limits.comp_zero]
    exact (functionalEquiv Z).map_eq_zero_iff.mp h)

include hp in
theorem central_positiveRow {Z : Center C} (hz : IsUnitaryCenter Z) (f : Z.1 ⟶ 𝟙_ C) :
    B.PositiveRow (fun i => functionalInner f
      (transfer p (Q.indices (B.dual i)).rep Z f)) := by
  simpa only [functionalAction_basis] using
    B.vector_positiveRow (Q.functionalAction p Z) functionalInner functionalInner_star
      functionalInner_nonneg (Q.functionalAction_adjoint p hp hz) f

include hp in
theorem positiveRow_central {f : I → ℂ} (h : B.PositiveRow f) :
    ∃ Z : Center C, IsUnitaryCenter Z ∧ ∃ u : Z.1 ⟶ 𝟙_ C,
      ∀ i, f i = functionalInner u (transfer p (Q.indices (B.dual i)).rep Z u) := by
  obtain ⟨Z,hz,⟨e⟩⟩ := unitarise_center (centralInductionObj (C := C) ℂ (𝟙_ C))
  refine ⟨Z,hz,?_⟩
  simpa only [functionalAction_basis] using
    B.positiveRow_vector (Q.functionalAction p Z) functionalInner functionalInner_star
      functionalInner_nonneg (Q.functionalAction_adjoint p hp hz) functionalInner_definite
      (functionalEquiv Z e.inv) (fun _ => Q.separating_functional p e.symm) h

end CatLib.Categorification
