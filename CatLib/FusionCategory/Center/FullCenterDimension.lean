/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:51:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterTrace
public import CatLib.FusionCategory.Center.FullCenterNonzero
public import CatLib.FusionCategory.Dimension.Casimir

/-! # Nondegeneracy and categorical dimension of the full center -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory FusionCenter Bimodule FrobeniusPairing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (p : PivotalStructure C) (sp : p.IsSpherical)
  (A : Mon C) [Simple ((toActionModules A A).obj (Bimod.regular A))]
  (nd : Nondegenerate p A.X) (P : FullCenter A.X)

include sp nd in
private theorem trace_ne_zero : ((centerPivotal p).dim P.obj).asHom ≠ 0 := by
  let := FusionCategory.center ℂ C
  have n := dimension_ne_zero p sp A nd P
  rw [← pivotalDimension_centerPivotal ℂ p] at n
  intro z
  exact n ((map_eq_zero_iff (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm
    (TensorCategory.unitEndEquiv (k := ℂ) (C := Center C)).symm.injective).mpr (End.ext z))

include sp nd in
theorem nondegenerate : Nondegenerate (centerPivotal p) P.obj := by
  let := FusionCategory.center ℂ C
  obtain ⟨ne,ss,irr⟩ := simple_modules A
  have h := (P.lagrangian ℂ ss irr).1
  let := simple_of_haploid (Mon.mk P.obj) h.1.2 h.2
  apply nondegenerate_of_dimension ℂ (centerPivotal p) (Mon.mk P.obj)
  exact trace_ne_zero p sp A nd P

include sp nd in
/-- Kong–Runkel, Proposition 2.7(ii). The spherical dimension of Z(A)
equals the global dimension of C, without positivity. -/
theorem categorical_dimension [Fintype (SimpleClass C)] :
    letI := FusionCategory.center ℂ C
    pivotalDimension ℂ (centerPivotal p) P.obj =
      ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2 := by
  let := FusionCategory.center ℂ C
  obtain ⟨ne,ss,irr⟩ := simple_modules A
  let s := fun i : SimpleClass C => p.iso.app i.rep
  rw [← intrinsic_eq_spherical s p sp,← P.drinfeld_trace ℂ ss irr s]
  let q := centerPivotal p
  let f := toDual (regularTrace q P.obj)
  let : IsIso f := nondegenerate p sp A nd P
  let : IsIso (rightAdjointMate f) := (dualIso (asIso f)).isIso_hom
  change quantumDimension ℂ (q.iso.hom.app P.obj) = _
  apply congrArg (quantumDimension ℂ)
  apply (cancel_mono (rightAdjointMate f)).mp
  exact (show q.iso.hom.app P.obj ≫ rightAdjointMate f = f from trace_symmetric q).trans
    (drinfeld_mate (regularTrace q P.obj)).symm

include sp nd in
/-- The product after coproduct is the identity, and the counit after
unit is invertible for the canonical structure. -/
theorem normalized_special :
    let c := canonical (nondegenerate p sp A nd P)
    c.comul ≫ MonObj.mul (X := P.obj) = 𝟙 P.obj ∧
      IsIso (MonObj.one (X := P.obj) ≫ c.counit) := by
  let := FusionCategory.center ℂ C
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
  refine ⟨canonical_normalized _,isIso_of_hom_simple ?_⟩
  rw [canonical_dimension]
  exact trace_ne_zero p sp A nd P

end CatLib.FullCenter
