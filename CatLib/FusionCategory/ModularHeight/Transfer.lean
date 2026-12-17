/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:10:27 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Central
public import CatLib.FusionCategory.ModularHeight.Slope
public import CatLib.FusionCategory.Center.PivotalRestriction
public import CatLib.FusionCategory.DrinfeldDimension
public import CatLib.FusionCategory.Witt.CenterPositivity
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # Slope order under central dominance

The slope on the target of a dominant central functor comes from the
slope on the source if the central lift is fully faithful. Thus its
order can be evaluated before condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalDescent
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [BraidedCategory C]
  [FusionCategory k D] (F : C ⥤ Center D) [F.Braided] [F.Additive] [F.Linear k]
  (t : BraidingTwist C) (p : PivotalStructure D) (hp : Induces F t p)

include hp in
omit [F.Additive] in
/-- The two dimensions agree on simple objects of the source. The image
need not be simple in the target. -/
theorem dimension (X : C) [Simple X] :
    pivotalDimension k p (F.obj X).1 = pivotalDimension k t.toPivotal X := by
  let := FusionCategory.center k D
  obtain ⟨z, hz⟩ := endomorphism_simple_eq_smul_id k (show X ⟶ X from t.θ.hom.app X)
  change z • 𝟙 X = t.θ.hom.app X at hz
  have h : p.iso.hom.app (F.obj X).1 = z • centerDrinfeld (F.obj X) := by
    erw [← hp X, ← hz, F.map_smul, F.map_id]
    change (z • 𝟙 (F.obj X).1) ≫ _ = _
    rw [Linear.smul_comp, Category.id_comp]
  have g : t.toPivotal.iso.hom.app X = z • (drinfeldIso X).hom := by
    change t.θ.hom.app X ≫ (drinfeldIso X).hom = _
    erw [← hz, Linear.smul_comp, Category.id_comp]
  change quantumDimensionLinear k (F.obj X).1 (p.iso.hom.app (F.obj X).1) =
    quantumDimensionLinear k X (t.toPivotal.iso.hom.app X)
  rw [h, g, map_smul, map_smul]
  exact congrArg (z • ·) ((drinfeldDimension_underlying k (F.obj X)).symm.trans
    (drinfeldDimension_map k F X))

variable [F.Full]

include hp in
omit [F.Additive] in
/-- The slope automorphism pulls back along the central functor. -/
theorem slope_map_simple (i : SimpleClass C) :
    (pivotalSlopeAut k p).app (F.obj i.rep).1 =
      (F.map ((pivotalSlopeAut k t.toPivotal).app i.rep)).f := by
  let s := pivotalSlopeAut k p
  let X := i.rep
  let V := (F.obj X).1
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (F.preimage (s.centralEnd (F.obj i.rep)))
  have hs : s.app V = c • 𝟙 V := by
    have a := congrArg F.map hc
    rw [F.map_smul, F.map_id, F.map_preimage] at a
    exact congrArg Center.Hom.f a.symm
  have dual : pivotalDimension k p (Vᘁ : D) = pivotalDimension k t.toPivotal (i.repᘁ : C) := by
    let := simple_rightDual k i.rep
    let G := F ⋙ Center.forget D
    let e : (Vᘁ : D) ≅ (F.obj (i.repᘁ : C)).1 :=
      Frobenius.PivotalTransport.dualComparison G i.rep
    rw [← dimension F t p hp (i.repᘁ : C)]
    exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (pivotalDimension_iso p e)
  have eq : c = pivotalSlope k t.toPivotal i := by
    apply (eq_div_iff (show pivotalDimension k t.toPivotal i.rep ≠ 0 from
      simple_quantumDimension_ne_zero k (X := i.rep) (t.toPivotal.iso.app i.rep))).mpr
    rw [← dual, ← dimension F t p hp i.rep, ← pivotalSlopeAut_trace]
    change c * pivotalDimension k p V = quantumDimension k (s.app V ≫ p.iso.hom.app V)
    rw [hs, Linear.smul_comp, Category.id_comp]
    exact ((quantumDimensionLinear k V).map_smul c _).symm
  rw [pivotalSlopeAut_app, F.map_smul, F.map_id, ← eq]
  exact hs

include hp in
theorem slope_map (X : C) :
    (pivotalSlopeAut k p).app (F.obj X).1 = (F.map ((pivotalSlopeAut k t.toPivotal).app X)).f := by
  let G := F ⋙ Center.forget D
  let s := pivotalSlopeAut k p
  let a := pivotalSlopeAut k t.toPivotal
  change s.app (G.obj X) = G.map (a.app X)
  apply Semisimple.map_ext_simple G (IsMultifusionCategory.semisimple (k := k) X)
  intro i f
  have eq : s.app (G.obj i.rep) = G.map (a.app i.rep) := slope_map_simple F t p hp i
  rw [s.naturality, eq, ← G.map_comp, ← a.naturality, G.map_comp]

variable [F.Faithful]

include hp in
theorem slope_pow_iff (dom : ∀ A, ∃ X, Nonempty (Retract A (F.obj X).1)) (m : ℕ) :
    (∀ i, pivotalSlope k p i ^ m = 1) ↔ pivotalSlopeAut k t.toPivotal ^ m = 1 := by
  let G := F ⋙ Center.forget D
  let s := pivotalSlopeAut k p
  let a := pivotalSlopeAut k t.toPivotal
  have h (X : C) : (s ^ m).app (G.obj X) = G.map ((a ^ m).app X) := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_app, one_app, G.map_id]
    | succ m ih =>
      have he : s.app (G.obj X) = G.map (a.app X) := slope_map F t p hp X
      rw [pow_succ, pow_succ, mul_app, mul_app, ih, he, G.map_comp]
  rw [← pivotalSlopeAut_pow_eq_one_iff]
  change s ^ m = 1 ↔ a ^ m = 1
  constructor
  · intro e
    apply TensorIdentityAut.ext
    intro X
    apply G.map_injective
    rw [← h, e, one_app, one_app, G.map_id]
  · intro e
    apply TensorIdentityAut.ext
    intro A
    obtain ⟨X, ⟨i⟩⟩ := dom A
    apply (cancel_epi i.r).mp
    change (show G.obj X ⟶ A from i.r) ≫ _ = _
    rw [naturality, h, e, one_app, G.map_id, one_app, Category.id_comp, Category.comp_id]

end CatLib.PivotalDescent
