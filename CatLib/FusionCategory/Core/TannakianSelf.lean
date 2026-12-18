/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:33:27 +08:00
-/
module

public import CatLib.FusionCategory.Core.WholeOrbit
public import CatLib.FusionCategory.Core.ScalarBraiding
public import CatLib.FusionCategory.Grading.TambaraYamagamiSplitting

/-! # Self-braidings of invertibles in Tannakian subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory subBraided
open FusionCenter PointedBraiding
variable {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory ℂ C]
  [Fintype (SimpleClass C)]
local notation "Inv" => invertibles ℂ C
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

theorem Tannakian.self_one {S : ClosedSimpleClasses ℂ C} (t : S.Tannakian)
    (w : IsWeaklyIntegralFusion (C := C) ℂ) (X : C) (i : IsTensorInvertible X)
    (hx : S.property X) : (β_ X X).hom = (1 : ℂ) • 𝟙 _ := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := i.simple
  let a := SimpleClass.of X
  let e : a.rep ≅ X := SimpleClass.repOfIso X
  have m := S.property.prop_of_iso e.symm hx
  obtain ⟨n,hn⟩ := t.2 a.rep m
  obtain ⟨r,pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral w)
  have inv := i.of_iso e.symm
  have d := fusionFPDim_rep_of_invertible ℂ a inv
  have h := pos.self_braiding_eq_twist a d
  have c : (β_ a.rep a.rep).hom ≫ (β_ a.rep a.rep).hom = 𝟙 _ :=
    t.1 ((S.simple_rep a).mp m) _ m
  let := (inv.tensor inv).simple
  rw [h,Linear.smul_comp,Category.id_comp,smul_smul,← sq] at c
  have sqt : twistScalar ℂ r a ^ 2 = 1 :=
    smul_left_injective ℂ (id_nonzero _) (c.trans (one_smul ℂ _).symm)
  apply self_iso e.symm
  rcases sq_eq_one_iff.mp sqt with ht | ht
  · rwa [ht] at h
  have dim := pos a
  rw [d,Complex.ofReal_one] at dim
  change quantumDimension ℂ (r.θ.hom.app a.rep ≫ (drinfeldIso a.rep).hom) = _ at dim
  rw [← twistScalar_smul_id ℂ r a,ht] at dim
  change quantumDimension ℂ (((-1 : ℂ) • 𝟙 a.rep) ≫ (drinfeldIso a.rep).hom) = _ at dim
  rw [Linear.smul_comp,Category.id_comp,
    show quantumDimension ℂ ((-1 : ℂ) • (drinfeldIso a.rep).hom) =
      (-1 : ℂ) • drinfeldDimension ℂ a.rep from
        (quantumDimensionLinear ℂ a.rep).map_smul _ _,hn,smul_eq_mul] at dim
  have f := congrArg Complex.re dim
  simp at f
  linarith

end CatLib.ClosedSimpleClasses
