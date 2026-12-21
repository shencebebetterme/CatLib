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
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

theorem Tannakian.self_one {S : ClosedSimpleClasses k C} (t : S.Tannakian)
    (w : IsWeaklyIntegralFusion (C := C) k) (X : C) (i : IsTensorInvertible X)
    (hx : S.property X) : (β_ X X).hom = (1 : k) • 𝟙 _ := by
  let := FusionCategory.simpleUnit (C := C) k
  let := i.simple
  let a := SimpleClass.of X
  let e : a.rep ≅ X := SimpleClass.repOfIso X
  have m := S.property.prop_of_iso e.symm hx
  obtain ⟨n,hn⟩ := t.2 a.rep m
  obtain ⟨r,pos⟩ := w.ribbon_integral_simples
  have inv := i.of_iso e.symm
  have d := fusionFPDim_rep_of_invertible k a inv
  have hd : ribbonTrace k r a.rep (𝟙 _) = 1 := by
    simpa only [Nat.cast_one] using pos a 1 (by rw [d,Nat.cast_one])
  have h := RibbonStructure.self_braiding_of_dimension_one k r a inv hd
  have c : (β_ a.rep a.rep).hom ≫ (β_ a.rep a.rep).hom = 𝟙 _ :=
    t.1 ((S.simple_rep a).mp m) _ m
  let := (inv.tensor inv).simple
  rw [h,Linear.smul_comp,Category.id_comp,smul_smul,← sq] at c
  have sqt : twistScalar k r a ^ 2 = 1 :=
    smul_left_injective k (id_nonzero _) (c.trans (one_smul k _).symm)
  apply self_iso e.symm
  rcases sq_eq_one_iff.mp sqt with ht | ht
  · rwa [ht] at h
  have dim := (ribbonTrace_id_eq_pivotalDimension k r a.rep).symm.trans hd
  change quantumDimension k (r.θ.hom.app a.rep ≫ (drinfeldIso a.rep).hom) = _ at dim
  rw [← twistScalar_smul_id k r a,ht] at dim
  change quantumDimension k (((-1 : k) • 𝟙 a.rep) ≫ (drinfeldIso a.rep).hom) = _ at dim
  rw [Linear.smul_comp,Category.id_comp,
    show quantumDimension k ((-1 : k) • (drinfeldIso a.rep).hom) =
      (-1 : k) • drinfeldDimension k a.rep from
        (quantumDimensionLinear k a.rep).map_smul _ _,hn,smul_eq_mul] at dim
  rw [neg_one_mul,neg_eq_iff_add_eq_zero] at dim
  have nz : (n : k) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  exact (nz dim).elim

end CatLib.ClosedSimpleClasses
