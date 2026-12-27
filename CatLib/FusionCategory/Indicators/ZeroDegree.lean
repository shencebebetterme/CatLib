/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/FrobeniusSchur/LoopIntegral.lean.
-/
module
public import CatLib.NumberTheory.IndicatorCyclotomicField
public import CatLib.FusionCategory.Indicators.TwistLevelField

public import CatLib.FusionCategory.Center.CentralAverage
public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.FusionCategory.Indicators.AnnularReciprocity

/-! # The zero-degree annular cut

The two orientations of a loop on the vacuum multiplicity space are
the transfer actions of an object and of its dual. Cutting the annulus
along the other direction gives a multiplicity with no winding.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section Closure
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (p : PivotalStructure C)

attribute [local instance 2000] RightRigidCategory.rightDual in
/-- A unit-labelled strand acts as the identity, without choosing bases. -/
theorem annularTransfer_unit (V : C) (Z : Center C) (f : Z.1 ⟶ V) :
    annularTransfer p ((λ_ V).hom ≫ (ρ_ V).inv) Z f = f := by
  have h : (Z.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ f ≫ (λ_ V).hom ≫ (ρ_ V).inv = f ▷ (𝟙_ C) := by
    rw [Z.2.β_unit_hom]
    monoidal
  let U := 𝟙_ C
  let D := (Uᘁ : C)
  have hdim : p.dim U = 1 := p.dim_unit
  have hv : η_ U D ≫ pivotalCap p U = 𝟙 U := congrArg End.asHom hdim
  unfold annularTransfer
  rw [h, ← Category.comp_id (f ▷ (𝟙_ C)), pivotalRightClosure_precomp]
  simp only [pivotalRightClosure, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc]
  rw [hv, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

theorem pivotalCap_rightDual (V : C) :
    pivotalCap p (Vᘁ : C) = (Vᘁ : C) ◁ p.iso.inv.app V ≫ ε_ V (Vᘁ : C) := by
  rw [pivotalCap, pivotal_dual_component p (Iso.ext (pivotal_unit_component p))]
  exact rightAdjointMate_comp_evaluation _

omit [RigidCategory C] in
private theorem closeStrand_slide {Z X A B : C} (u : 𝟙_ C ⟶ X ⊗ A) (t : A ⟶ B)
    (v : X ⊗ B ⟶ 𝟙_ C) (g : Z ⊗ X ⟶ X) :
    closeStrand (u ≫ X ◁ t) v g = closeStrand u (X ◁ t ≫ v) g := by
  unfold closeStrand
  calc
    _ = 𝟙 Z ⊗≫ Z ◁ u ⊗≫ ((Z ⊗ X) ◁ t ≫ g ▷ B) ⊗≫ v := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The opposite cut at the unit is the ordinary transfer of the dual. -/
theorem annularTransferLeft_unit (V : C) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    annularTransferLeft p ((λ_ V).hom ≫ (ρ_ V).inv) Z f = transfer p (Vᘁ : C) Z f := by
  unfold transfer
  rw [pivotalCap_rightDual, ← closeStrand_slide]
  dsimp only [annularTransferLeft, closeStrand, rotationCup]
  monoidal
end Closure

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C)

/-- The trace of the class of V on the vacuum multiplicity space at Z. -/
def loopTrace (Z : Center C) (V : C) : ℂ :=
  LinearMap.trace ℂ _ (functionalAction p Z (of V))

/-- Integrality of the loop trace follows from the finite free Grothendieck ring. -/
theorem loopTrace_isIntegral (Z : Center C) (V : C) : IsIntegral ℤ (loopTrace p Z V) := by
  let : Module.Finite ℤ (GrothendieckRing C) := Module.Finite.of_basis (simpleBasis ℂ)
  exact integral_trace_of_integral_endomorphism
    ((IsIntegral.of_finite ℤ (of V)).map (functionalAction p Z).toIntAlgHom)

theorem loopTrace_iso {Z W : Center C} (e : Z ≅ W) (V : C) :
    loopTrace p Z V = loopTrace p W V := by
  let E : (Z.1 ⟶ 𝟙_ C) ≃ₗ[ℂ] (W.1 ⟶ 𝟙_ C) := Linear.homCongr ℂ ((Center.forget C).mapIso e) (Iso.refl (𝟙_ C))
  have h : E.conj (functionalAction p Z (of V)) = functionalAction p W (of V) := by
    ext f
    change E (functionalAction p Z (of V) (E.symm f)) = functionalAction p W (of V) f
    rw [functionalAction_of, functionalAction_of]
    change (e.inv.f ≫ transfer p V Z (e.hom.f ≫ f ≫ 𝟙 _)) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.comp_id, transfer_precomp, ← Category.assoc, ← Center.comp_f,
      Iso.inv_hom_id, Center.id_f, Category.id_comp]
  exact (LinearMap.trace_conj' (functionalAction p Z (of V)) E).symm.trans (congrArg (LinearMap.trace ℂ _) h)

theorem loopTrace_congr (Z : Center C) {V W : C} (e : V ≅ W) :
    loopTrace p Z V = loopTrace p Z W := by
  rw [loopTrace, loopTrace, GrothendieckRing.of_iso e]

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "I" => SimpleClass (Center C)
local notation "H" => centerNormalizedS p r
local notation "δ" => fusionDualClass (C := Center C) ℂ
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i)^2

include hs ht

/-- The zero-degree boundary of annular reciprocity. -/
theorem loopTrace_dual (i : I) (V : C) :
    loopTrace p (δ i).rep (Vᘁ : C) =
      ∑ j : I, H i j * (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ) := by
  let K : 𝟙_ C ⊗ V ⟶ V ⊗ 𝟙_ C := (λ_ V).hom ≫ (ρ_ V).inv
  have un (j : I) : annularTransferLinear ℂ p K j.rep = 1 := by
    ext f
    exact annularTransfer_unit p V j.rep f
  have op (Z : Center C) : annularTransferLeftLinear p K Z = functionalAction p Z (of (Vᘁ : C)) := by
    ext f
    rw [functionalAction_of]
    exact annularTransferLeft_unit p V Z f
  have h := annular_trace_reciprocity p hs r ht K i
  rw [loopTrace_iso p (fusionDualClassRepIso ℂ i), loopTrace]
  simpa only [un, op, LinearMap.trace_one] using h.symm

/-- A closed loop on the vacuum space is the normalized Hopf transform of
the ordinary restriction multiplicities, including at nonsimple objects V. -/
theorem loopTrace_eq (i : I) (V : C) :
    loopTrace p i.rep V = ∑ j : I, H i j * (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ) := by
  refine (loopTrace_congr p i.rep (p.iso.app V)).trans ?_
  have h := loopTrace_dual p hs r ht (δ i) (Vᘁ : C)
  rw [fusionDualClass_involutive] at h
  refine h.trans ?_
  let perm := (fusionDualClass_involutive (C := Center C) ℂ).toPerm δ
  rw [← Equiv.sum_comp perm]
  apply Finset.sum_congr rfl
  intro j _
  change r.sMatrix ℂ (δ i) (δ j) / D *
    (Module.finrank ℂ ((δ j).rep.1 ⟶ (Vᘁ : C)) : ℂ) = _
  rw [dual_restriction_multiplicity, sMatrix_dual_left, sMatrix_dual_right, Complex.conj_conj]
  rfl

/-- Reversing the oriented strand complex-conjugates the trace. -/
theorem loopTrace_conj (i : I) (V : C) :
    conj (loopTrace p i.rep V) = loopTrace p i.rep (Vᘁ : C) := by
  have h := loopTrace_dual p hs r ht (δ i) V
  rw [fusionDualClass_involutive] at h
  rw [loopTrace_eq p hs r ht, h, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change conj (r.sMatrix ℂ i j / D * _) = r.sMatrix ℂ (δ i) j / D * _
  simp only [map_mul, map_natCast, map_div₀, sMatrix_dual_left, map_sum, map_pow,
    sphericalDimension_real p hs]

/-- The twist period already suffices for the loop trace, with no additional
factor from the winding number. -/
theorem loopTrace_mem_twistField {N : ℕ} [NeZero N] (period : ∀ i, twistScalar ℂ r i ^ N = 1)
    (i : I) (V : C) : loopTrace p i.rep V ∈ indicatorValueField ℂ N := by
  rw [loopTrace_eq p hs r ht]
  apply (indicatorValueField ℂ N).sum_mem
  intro j _
  apply (indicatorValueField ℂ N).mul_mem _ ((indicatorValueField ℂ N).natCast_mem _)
  have root := Complex.isPrimitiveRoot_exp _ (NeZero.ne N)
  rw [indicatorValueField_eq_adjoin_root root]
  exact normalized_sMatrix_mem_twistLevelField p hs r ht period root i j

end CatLib.FusionCenter
