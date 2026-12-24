/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:34:24 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Cup
public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Unitarity.PositiveClosure

/-! # The norm change under rotation of fusion channels

Taking a partial pivotal trace of `v† w` gives the inner product
in the rotated space, up to the comparison scalar between the chosen
cap and the dagger of the cup. Its full trace can be computed by
cyclicity before taking the partial trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

attribute [local instance] simpleUnit

variable {A S V : C} (p : PivotalStructure C)

theorem scalar_trace (X : C) (z : ℂ) :
    pivotalEndTrace p (z • 𝟙 X) = (z * pivotalDimension ℂ p X) • 𝟙 (𝟙_ C) := by
  rw [pivotalEndTrace,Linear.smul_comp,id_comp,quantumDimension_asHom ℂ]
  exact congrArg (· • 𝟙 (𝟙_ C)) ((quantumDimensionLinear ℂ X).map_smul z (p.iso.hom.app X))

variable [Simple A] [Simple S]
variable (a : pivotalDimension ℂ p A = (fusionFPDim ℂ A : ℂ))
  (s : pivotalDimension ℂ p S = (fusionFPDim ℂ S : ℂ))

include a s in
theorem close_vertex (v w : S ⟶ A ⊗ V) :
    pivotalPartialRight p (dagger v ≫ w) =
      (coeff v w * ((fusionFPDim ℂ S : ℂ) / fusionFPDim ℂ A)) • 𝟙 A := by
  let h := pivotalPartialRight p (dagger v ≫ w)
  have b : pivotalEndTrace p (w ≫ dagger v) = pivotalEndTrace p h :=
    (pivotalEndTrace_cyclic p _ _).trans (congrArg End.asHom (trace_partial_right p _))
  obtain ⟨c,e⟩ := endomorphism_simple_eq_smul_id ℂ h
  rw [← restore,scalar_trace,← e,scalar_trace,a,s] at b
  have k := smul_left_injective ℂ (id_nonzero (𝟙_ C)) b
  rw [show pivotalPartialRight p (dagger v ≫ w) = _ from e.symm,← mul_div_assoc,k,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (fp_positive A).ne')]

def turn (v : S ⟶ A ⊗ V) : A ⟶ S ⊗ (Vᘁ : C) :=
  tensorRightHomEquiv A V (Vᘁ) S (dagger v)

omit [Simple A] [Simple S] in
theorem turn_surjective (f : A ⟶ S ⊗ (Vᘁ : C)) : ∃ v : S ⟶ A ⊗ V, turn v = f := by
  obtain ⟨v,rfl⟩ := (tensorRightHomEquiv A V (Vᘁ) S).surjective f
  exact ⟨dagger v,by rw [turn,DaggerCategory.dagger_dagger]⟩

omit [Simple A] [Simple S] in
theorem turn_apply (v : S ⟶ A ⊗ V) : turn v =
    (ρ_ A).inv ≫ A ◁ η_ V (Vᘁ) ≫ (α_ A V (Vᘁ : C)).inv ≫ dagger v ▷ (Vᘁ : C) := rfl

variable {c : ℂ} (cap : pivotalCap p V = c • dagger (η_ V (Vᘁ)))

include cap in
omit [Simple A] [Simple S] in
theorem turn_close (v w : S ⟶ A ⊗ V) :
    c • (turn v ≫ dagger (turn w)) = pivotalPartialRight p (dagger v ≫ w) := by
  have r : dagger (ρ_ A).inv = (ρ_ A).hom := (rightUnitor_unitary _).symm
  have l : dagger (α_ A V (Vᘁ : C)).inv = (α_ A V (Vᘁ : C)).hom :=
    (associator_unitary _ _ _).symm
  simp only [turn_apply,pivotalPartialRight,cap,DaggerCategory.dagger_comp,
    DaggerCategory.dagger_dagger,dagger_whiskerRight,dagger_whiskerLeft,comp_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,r,l,Linear.smul_comp,Linear.comp_smul,assoc]

omit [Simple A] in
theorem turn_expand (v : S ⟶ A ⊗ V) :
    ∑ i, coeff v (vertex S (A ⊗ V) i) • turn (vertex S (A ⊗ V) i) = turn v := by
  let L := (tensorRightHomLinearEquiv ℂ A V (Vᘁ) S).toLinearMap
  have k := congrArg L (congrArg (daggerMap _ _) (vertex_expand v))
  simp only [map_sum,map_smulₛₗ] at k
  simp_rw [← coeff_star v]
  exact k

include cap a s in
theorem turn_kernel :
    c • (∑ i, paired (turn (vertex S (A ⊗ V) i))) =
      ((fusionFPDim ℂ S : ℂ) / fusionFPDim ℂ A) • kernel A (S ⊗ (Vᘁ : C)) := by
  rw [smul_sum]
  apply weighted_kernel
  intro f
  obtain ⟨v,rfl⟩ := turn_surjective f
  refine Eq.trans ?_ (congrArg (((fusionFPDim ℂ S : ℂ) / fusionFPDim ℂ A) • ·)
    (turn_expand v))
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← assoc,← Linear.smul_comp,turn_close p cap,close_vertex p a s,
    Linear.smul_comp,id_comp,mul_comm (coeff _ _),mul_smul]

end CatLib.LongoRehren
