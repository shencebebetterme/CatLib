/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherTraceContraction
public import CatLib.FusionCategory.Indicators.HigherRotationFrame
public import CatLib.FusionCategory.Indicators.HigherRotationIndicator

/-! # Computing the cut trace from the cyclic rotation

The test pairing on the induction end reduces to the trace of the
inverse rotation on the invariant subspace of a homogeneous tensor power.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- The inverse rotation has the n-th power of the forward rotation in
degree n+1. -/
def inverseRotationIndicator (p : PivotalStructure C) (T : C) (n : ℕ) : ℂ :=
  LinearMap.trace ℂ _ ((cyclicRotationLinear ℂ p T n)^n)

/-- The invariant-tensor trace of the reverse rotation is cyclotomic. -/
theorem inverseRotationIndicator_mem (p : PivotalStructure C) (T : C) (n : ℕ) :
    inverseRotationIndicator p T n ∈ indicatorValueField ℂ (n+1) := by
  apply finiteOrderTrace_mem_indicatorValueField
  rw [← pow_mul, Nat.mul_comm, pow_mul,
    cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)), one_pow]

/-- The trace of an endomorphism of the tensor unit is the original scalar. -/
theorem pivotalEndTrace_unit (p : PivotalStructure C) (s : 𝟙_ C ⟶ 𝟙_ C) :
    pivotalEndTrace p s = s := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ s
  rw [← ha]
  have dim : (leftQuantumTrace (p.iso.hom.app (𝟙_ C))).asHom = 𝟙 _ := by
    rw [pivotal_unit_component]; exact congrArg End.asHom leftQuantumTrace_doubleDualUnit
  simpa [pivotalEndTrace, leftQuantumTrace, Linear.smul_comp, Linear.comp_smul] using congrArg (a • ·) dim

/-- In homogeneous coordinates, a single contraction around the cut is
the inverse of the cyclic rotation linear map. -/
theorem wordRotation_frame_trace (p : PivotalStructure C) (V : C) (n : ℕ)
    {S : C} (e : S ≅ tensorPowerObject (Vᘁ : C) (n+1))
    (tail : S ≅ tensorPowerObject (Vᘁ : C) n ⊗ (Vᘁ : C))
    (head : (Vᘁ : C) ⊗ tensorPowerObject (Vᘁ : C) n ≅ S)
    (htail : tail ≪≫ whiskerLeftIso _ (ρ_ (Vᘁ : C)).symm ≪≫ powerCut (Vᘁ : C) n 1 (n+1) (by omega) = e)
    (hhead : whiskerRightIso (ρ_ (Vᘁ : C)) _ ≪≫ head ≪≫ e = powerCut (Vᘁ : C) 1 n (n+1) (by omega))
    {J : Type*} [Fintype J] (a : J → (𝟙_ C ⟶ S)) (b : J → (S ⟶ 𝟙_ C))
    (frame : ∀ f : 𝟙_ C ⟶ S, ∑ j, (f ≫ b j) ≫ a j = f) :
    (∑ j, rotateLastForm p (a j ≫ tail.hom) ≫ head.hom ≫ b j) =
      inverseRotationIndicator p (Vᘁ : C) n • 𝟙 (𝟙_ C) := by
  let T := (Vᘁ : C)
  let U := tensorPowerObject T n
  let E := Linear.homCongr ℂ (Iso.refl (𝟙_ C)) e
  let R := cyclicRotationLinear ℂ p T n
  let Q := E.symm.conj (R^n)
  let H := powerCut T 1 n (n+1) (by omega)
  let L := powerCut T n 1 (n+1) (by omega)
  have h₁ : e.hom ≫ H.inv = head.inv ≫ (ρ_ T).inv ▷ U := by
    apply (cancel_mono H.hom).mp
    have he := congrArg Iso.hom hhead
    change (ρ_ T).hom ▷ U ≫ head.hom ≫ e.hom = H.hom at he
    simp only [Category.assoc, H.inv_hom_id]
    rw [← he]
    simp
    exact Category.comp_id e.hom
  have h₂ : U ◁ (ρ_ T).inv ≫ L.hom = tail.inv ≫ e.hom := by
    have he := congrArg Iso.hom htail
    change tail.hom ≫ U ◁ (ρ_ T).inv ≫ L.hom = e.hom at he
    rw [← he, Iso.inv_hom_id_assoc]
  have back (f : 𝟙_ C ⟶ S) : Q f = rotateLastForm p (f ≫ tail.hom) ≫ head.hom := by
    let v := rotateLastForm p (f ≫ tail.hom)
    have inv : R (E (v ≫ head.hom)) = E f := by
      change rotateForm p (tensorPowerObject T 1) U
        ((((𝟙 _ ≫ v ≫ head.hom) ≫ e.hom) ≫ H.inv)) ≫ L.hom = (𝟙 _ ≫ f) ≫ e.hom
      simp only [Category.id_comp, Category.assoc, h₁, Iso.hom_inv_id_assoc]
      rw [rotateForm_natural_first, Category.assoc, h₂,
        show rotateForm p T U v = f ≫ tail.hom from
          rotateForm_rotateLast p (Iso.ext (pivotal_unit_component p)) _, Category.assoc, Iso.hom_inv_id_assoc]
    apply E.injective
    calc
      E (Q f) = (R^n) (E f) := by simp [Q]; rfl
      _ = (R^(n+1)) (E (v ≫ head.hom)) := by rw [pow_succ, Module.End.mul_apply, inv]
      _ = _ := by rw [show R^(n+1) = 1 from cyclicRotationLinear_pow ℂ p
            (Iso.ext (pivotal_unit_component p)) T n]; rfl
  have trace := rotationTrace_frame a b frame Q
  simp only [back, Category.assoc] at trace
  rw [show LinearMap.trace ℂ _ Q = inverseRotationIndicator p T n from
    LinearMap.trace_conj' (R^n) E.symm] at trace
  exact trace

variable [Fintype (SimpleClass C)]

/-- Resolve the entire induction cut against the inverse rotation. -/
theorem inverseTwist_cut_of_word_coordinates (p : PivotalStructure C) (hs : p.IsSpherical)
    (t : BraidingTwist (Center C)) (ht : CenterTwistInducedBy p t) (V : C) (n : ℕ)
    (e : appendTensor (Vᘁ : C) n (Vᘁ : C) ≅ tensorPowerObject (Vᘁ : C) (n+1))
    (tail : appendTensor (Vᘁ : C) n (Vᘁ : C) ≅ tensorPowerObject (Vᘁ : C) n ⊗ (Vᘁ : C))
    (head : (Vᘁ : C) ⊗ tensorPowerObject (Vᘁ : C) n ≅ appendTensor (Vᘁ : C) n (Vᘁ : C))
    (test : iterateRotationTest n (Vᘁ : C) (ε_ V (Vᘁ : C) ≫ η_ V (Vᘁ : C)) =
      wordRotationTest V tail.hom head.hom)
    (htail : tail ≪≫ whiskerLeftIso _ (ρ_ (Vᘁ : C)).symm ≪≫ powerCut (Vᘁ : C) n 1 (n+1) (by omega) = e)
    (hhead : whiskerRightIso (ρ_ (Vᘁ : C)) _ ≪≫ head ≪≫ e = powerCut (Vᘁ : C) 1 n (n+1) (by omega)) :
    let Z := centralInductionObj ℂ V
    let u := (End.of (t.θ.inv.app Z) ^ (n+1)).asHom
    quantumDimension ℂ ((FusionCenter.endCounitSection ℂ V ≫ u.f ≫ endCounit ℂ V) ≫ p.iso.hom.app V) =
      inverseRotationIndicator p (Vᘁ : C) n := by
  intro Z u
  let T := (Vᘁ : C)
  let S := appendTensor T n T
  let F := (FusionCenter.unitFamily ℂ V).app S
  let q := iterateEndRotation p n T F
  have cut := inverseTwist_power_unitCut ℂ p t ht V n
  change (leftQuantumTrace _).asHom = η_ V T ≫ q ≫ ε_ V T at cut
  obtain ⟨m, a, b, frame, family⟩ := unitFamily_resolution ℂ S
  have tr : η_ V T ≫ q ≫ ε_ V T = inverseRotationIndicator p T n • 𝟙 (𝟙_ C) := by
    calc
      _ = pivotalEndTrace p (q ≫ ε_ V T ≫ η_ V T) := by
        rw [← pivotalEndTrace_unit p (η_ V T ≫ q ≫ ε_ V T), pivotalEndTrace_cyclic, Category.assoc]
      _ = pivotalEndTrace p (F ≫ wordRotationTest V tail.hom head.hom) := by
        rw [← test]; exact iterateEndRotation_trace p (Iso.ext (pivotal_unit_component p)) _ _ _ _
      _ = ∑ j, pivotalEndTrace p ((V ◁ b j ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a j ▷ V) ≫
        wordRotationTest V tail.hom head.hom) := by
        rw [show F = _ from family V, Preadditive.sum_comp, pivotalEndTrace_sum]
      _ = _ := by
        simp_rw [wordRotationTest_rankOne p hs]
        exact wordRotation_frame_trace p V n e tail head htail hhead a b frame
  rw [quantumDimension_asHom ℂ] at cut
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact smul_left_injective ℂ (id_nonzero (𝟙_ C)) (cut.trans tr)

end CatLib
