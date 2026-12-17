/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:26:07 +08:00
-/
module

public import CatLib.FusionCategory.Center.DualMultiplicity
public import CatLib.FusionCategory.Center.InverseTwistMonodromy
public import CatLib.FusionCategory.Center.WindingOneTwistSymmetry
public import CatLib.FusionCategory.Indicators.GeneralizedWindingTrace
public import CatLib.FusionCategory.Indicators.RotationObjectIso

/-! # The winding-one formula and the Galois symmetry of twists in a center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Matrix
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "S" => centerNormalizedS p r
local notation "t" => twistScalar ℂ r
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i)^2

include hs in
/-- The generalized indicator of degree m+1 and winding one is the
adjoint Hopf matrix applied to the twist-weighted restriction multiplicities. -/
theorem centerWindingOneFormula : CenterWindingOneFormula p r ht := by
  classical
  intro i V m
  let := FusionCategory.ofExisting ℂ C
  let δ := fusionDualClass (C := Center C) ℂ
  let perm := (fusionDualClass_involutive (C := Center C) ℂ).toPerm δ
  let w := δ i
  let e : (w.repᘁ : Center C) ≅ i.rep :=
    (@SimpleClass.repOfIso _ _ _ (w.repᘁ : Center C) (simple_rightDual ℂ w.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (fusionDualClass_involutive ℂ i))
  have trace := induction_monodromy_inverseTwist_generalizedIndicator p hs r ht w.rep i e (Vᘁ : C) m
  have spectral := induction_inverseTwist_monodromy_spectral p r ht w (Vᘁ : C) (m+1)
  dsimp only at trace spectral
  rw [trace,mul_comm,mul_div_cancel_right₀ _ (sphericalGlobalDimension_ne_zero p hs)] at spectral
  let N := ribbonTwistLevel r
  let : NeZero N := ⟨(ribbonTwistLevel_pos r).ne'⟩
  have period : t i ^ N = 1 := (ribbonTwistLevel_dvd_iff r N).mp (dvd_refl N) i
  let ee : V ≅ ((Vᘁ : C)ᘁ : C) := p.iso.app V
  rw [←generalizedIndicator_conj_one p r ht i _ m period,
    generalizedIndicator_one_of_iso p r ht i ee m] at spectral
  apply (starRingEnd ℂ).injective
  refine spectral.trans ?_
  let F (j : L) := S w j * ((t j)⁻¹^(m+1) * (Module.finrank ℂ (j.rep.1 ⟶ (Vᘁ : C)) : ℂ))
  change ∑ j, F j = conj (∑ j : L, Sᴴ i j * (t j^(m+1) * (Module.finrank ℂ (j.rep.1 ⟶ V) : ℂ)))
  rw [←Equiv.sum_comp perm F,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change r.sMatrix ℂ (fusionDualClass ℂ i) (fusionDualClass ℂ j) / D *
    ((t (fusionDualClass ℂ j))⁻¹^(m+1) * (Module.finrank ℂ ((fusionDualClass ℂ j).rep.1 ⟶ (Vᘁ : C)) : ℂ)) = _
  simp only [map_mul,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_conj,map_pow,map_natCast,
    ←Complex.inv_eq_conj (ribbonTwist_norm_one r _),sMatrix_dual_left,sMatrix_dual_right,ribbonTwist_dual,
    dual_restriction_multiplicity]
  exact congrArg (fun x : ℂ => x / D * _) (sMatrix_swap r i j)

include hs ht in
/-- The square of every Galois automorphism acts on twists by its permutation
of the Hopf characters, in the center of any complex spherical fusion category. -/
theorem centerSquaredTwistSymmetry : CenterSquaredTwistSymmetry r :=
  centerSquaredTwistSymmetry_of_winding_one p hs r ht (centerWindingOneFormula p hs r ht)

end CatLib.FusionCenter
