/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:59:12 +08:00
-/
module

public import CatLib.FusionCategory.SeparableFactors
public import CatLib.TensorCategory.Module.TraceForm.Assembly
public import CatLib.FusionCategory.Center.FullCenterDimension

/-! # Full centers of arbitrary nondegenerate algebras -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory FusionCenter Bimodule FrobeniusPairing MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (p : PivotalStructure C) (sp : p.IsSpherical)
  (A : Mon C) (nd : Nondegenerate p A.X) (P : FullCenter A.X)

/-- The multiplicity of the vacuum in the full center detects exactly
whether the original algebra is nonzero. -/
theorem vacuum_pos_iff :
    0 < Module.finrank ℂ (𝟙_ (Center C) ⟶ P.obj) ↔ ¬ IsZero A.X := by
  let := FusionCategory.center ℂ C
  rw [Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨f,hf⟩ z
    exact hf (P.hom_ext _ _ (z.eq_of_tgt _ _))
  · intro n
    refine ⟨P.lift _ unit_central,fun z => n ?_⟩
    have w : η[A.X] = 0 := by
      have q := P.fac _ unit_central
      rw [z] at q
      exact q.symm.trans (zero_comp : (0 : 𝟙_ C ⟶ P.obj.1) ≫ P.map = 0)
    rw [IsZero.iff_id_eq_zero]
    have h := MonObj.one_mul A.X
    rw [w] at h
    simpa using congrArg (fun x => (λ_ A.X).inv ≫ x) h.symm

include sp nd in
/-- Kong–Runkel, Proposition 2.7(i), with d = Z₀₀. The canonical pairing
is perfect even if the algebra is not simple. -/
theorem factors [Fintype (SimpleClass C)] :
    letI := FusionCategory.center ℂ C
    Nondegenerate (centerPivotal p) P.obj ∧
      pivotalDimension ℂ (centerPivotal p) P.obj =
        (Module.finrank ℂ (𝟙_ (Center C) ⟶ P.obj) : ℂ) *
          ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  let := FusionCategory.center ℂ C
  obtain ⟨n,B,e,s,orth,total⟩ := simple_factors ℂ A (separable nd)
  let Q (i) := ofFusion ℂ (B i).X
  let a (i) := (e i).center P (Q i)
  have t : (∑ i, (a i).proj ≫ (a i).inc) = 𝟙 P.obj :=
    AlgebraFactor.center_total e total P Q
  have d (i) : Nondegenerate p (B i).X := (e i).nondegenerate p nd
  refine ⟨AlgebraFactor.assemble a t _ (fun i => nondegenerate p sp (B i) (d i) (Q i)),?_⟩
  have conn (i) : Module.finrank ℂ (𝟙_ (Center C) ⟶ (Q i).obj) = 1 := by
    obtain ⟨ne,ss,irr⟩ := simple_modules (B i)
    exact ((Q i).lagrangian ℂ ss irr).1.2
  rw [AlgebraFactor.dimension ℂ _ a t,AlgebraFactor.multiplicity ℂ _ a t
    (AlgebraFactor.center_orthogonal e P Q orth)]
  simp_rw [conn,fun i => categorical_dimension p sp (B i) (d i) (Q i)]
  simp

open scoped ZeroObject in
include sp in
/-- If the zero algebra is admitted by the unital algebra convention,
the condition d ≥ 1 in Proposition 2.7(i) requires an explicit exception. -/
theorem zero_exception [Fintype (SimpleClass C)] :
    letI := FusionCategory.center ℂ C
    ∃ (B : Mon C) (Q : FullCenter B.X), Nondegenerate p B.X ∧
      ¬ ∃ d : ℕ, 1 ≤ d ∧ pivotalDimension ℂ (centerPivotal p) Q.obj =
        (d : ℂ) * ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  let := FusionCategory.center ℂ C
  have z : IsZero (0 : C) := isZero_zero _
  let : MonObj (0 : C) := {
    one := 0
    mul := 0
    one_mul := z.eq_of_tgt _ _
    mul_one := z.eq_of_tgt _ _
    mul_assoc := z.eq_of_tgt _ _ }
  let B := Mon.mk (0 : C)
  let Q := ofFusion ℂ B.X
  have zd : IsZero (B.Xᘁ : C) := by
    rw [IsZero.iff_id_eq_zero,← rightAdjointMate_id]
    have w : 𝟙 B.X = 0 := z.eq_of_src _ _
    rw [w]
    simp [rightAdjointMate]
  have h : Nondegenerate p B.X := z.isIso zd _
  refine ⟨B,Q,h,?_⟩
  have n : Module.finrank ℂ (𝟙_ (Center C) ⟶ Q.obj) = 0 :=
    Nat.eq_zero_of_not_pos (fun a => (vacuum_pos_iff B Q).mp a z)
  rintro ⟨d,hd,w⟩
  rw [(factors p sp B h Q).2,n,Nat.cast_zero,zero_mul] at w
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (show d ≠ 0 by omega))
    (sphericalGlobalDimension_ne_zero p sp) w.symm

end CatLib.FullCenter
