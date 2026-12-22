/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionMarkovTrace

/-! # The Markov trace for the induction of an arbitrary object

Subtract the induced endomorphism defined by the unit coefficient. The
difference has trace zero. For an endomorphism in the image of induction,
resolve the identity into simple summands and move each projection through
the pivotal trace to reduce to the simple-object formula.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

def pivotalScalarTrace (p : PivotalStructure C) (X : C) : (X ⟶ X) →ₗ[k] k :=
  (quantumDimensionLinear k X).comp (Linear.rightComp k X (p.iso.hom.app X))

omit [IsAlgClosed k] in
theorem pivotalScalarTrace_cyclic (p : PivotalStructure C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    pivotalScalarTrace k p X (f ≫ g) = pivotalScalarTrace k p Y (g ≫ f) := by
  apply congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
  change leftQuantumTrace ((f ≫ g) ≫ p.iso.hom.app X) =
    leftQuantumTrace ((g ≫ f) ≫ p.iso.hom.app Y)
  rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← p.iso.hom.naturality f, Category.assoc]
  rfl

omit [IsAlgClosed k] in
/-- A resolution of the identity computes a trace from its diagonal components. -/
private theorem trace_resolution (p : PivotalStructure C) {V : C} (q : V ⟶ V)
    {ι : Type*} [Fintype ι] (B : ι → C) (a : ∀ i, B i ⟶ V) (b : ∀ i, V ⟶ B i)
    (total : ∑ i, b i ≫ a i = 𝟙 V) :
    pivotalScalarTrace k p V q = ∑ i, pivotalScalarTrace k p (B i) (a i ≫ q ≫ b i) := by
  calc
    _ = pivotalScalarTrace k p V ((∑ i, b i ≫ a i) ≫ q) := by rw [total, Category.id_comp]
    _ = _ := by
      rw [Preadditive.sum_comp, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Category.assoc, pivotalScalarTrace_cyclic, Category.assoc]

variable [Fintype (SimpleClass C)]

private abbrev ind := (inductionAdjunction (C := C) k).1

private theorem unit_coefficient_induced {X Y : C} (f : X ⟶ Y) :
    FusionCenter.endCounitSection k X ≫ ((ind k).map f).f ≫ endCounit k Y = f := by
  have counit (V : C) : (inductionAdjunction (C := C) k).2.counit.app V = endCounit k V := by
    change 𝟙 _ ≫ endCounit k V = _
    simp
  have hn := (inductionAdjunction (C := C) k).2.counit.naturality f
  change ((ind k).map f).f ≫ _ = _ ≫ f at hn
  rw [counit, counit] at hn
  rw [hn, ← Category.assoc, FusionCenter.endCounitSection_counit, Category.id_comp]

private theorem trace_induced_map (p : PivotalStructure C) (hs : p.IsSpherical) {V : C} (q : V ⟶ V) :
    pivotalScalarTrace k p (inductionEnd V) ((ind k).map q).f =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) * pivotalScalarTrace k p V q := by
  let I := ind (C := C) k
  let G := I ⋙ Center.forget C
  let : I.IsRightAdjoint := (inductionAdjunction k).2.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  let : G.Additive := inferInstanceAs (I ⋙ Center.forget C).Additive
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k V
  let B (i : Fin n) := (v i).rep
  let a i : B i ⟶ V := biproduct.ι B i ≫ e.inv
  let b i : V ⟶ B i := e.hom ≫ biproduct.π B i
  have total : ∑ i, b i ≫ a i = 𝟙 V := by
    simp only [a,b,Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have induced : ∑ i, G.map (b i) ≫ G.map (a i) = 𝟙 (G.obj V) := by
    simp_rw [← G.map_comp]
    rw [← G.map_sum, total, G.map_id]
  change pivotalScalarTrace k p _ (G.map q) = _
  rw [trace_resolution k p (G.map q) (fun i => G.obj (B i)) (fun i => G.map (a i)) (fun i => G.map (b i)) induced,
    trace_resolution k p q B a b total, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← G.map_comp, ← G.map_comp]
  let u := a i ≫ q ≫ b i
  let : Simple (B i) := inferInstanceAs (Simple (v i).rep)
  have h := InductionTrace.markovTrace_simple k p hs (I.map u)
  change _ = _ * quantumDimension k ((FusionCenter.endCounitSection k (B i) ≫
    ((ind k).map u).f ≫ endCounit k (B i)) ≫ _) at h
  rw [unit_coefficient_induced] at h
  exact h

/-- The trace of any central endomorphism of I(V) is the spherical global
dimension times the trace of its unit coefficient. -/
theorem markovTrace_all (p : PivotalStructure C) (hs : p.IsSpherical) {V : C}
    (t : centralInductionObj k V ⟶ centralInductionObj k V) :
    quantumDimension k (t.f ≫ p.iso.hom.app (inductionEnd V)) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) *
      quantumDimension k ((FusionCenter.endCounitSection k V ≫ t.f ≫ endCounit k V) ≫ p.iso.hom.app V) := by
  let s := FusionCenter.endCounitSection k V
  let e := endCounit k V
  let q := s ≫ t.f ≫ e
  let d : centralInductionObj k V ⟶ centralInductionObj k V := (ind k).map q
  have coef : s ≫ d.f ≫ e = q := unit_coefficient_induced k q
  have zero : s ≫ (t - d).f ≫ e = 0 := by
    change s ≫ (t.f - d.f) ≫ e = 0
    rw [Preadditive.sub_comp, Preadditive.comp_sub, coef, sub_self]
  have h := InductionTrace.trace_eq_zero_of_unit_coefficient_zero k p (t - d) zero
  change pivotalScalarTrace k p _ (t.f - d.f) = 0 at h
  rw [map_sub, sub_eq_zero] at h
  exact h.trans (trace_induced_map k p hs q)

/-- The ribbon trace in the center computes the same Markov trace on
induction, for every inducing object. -/
theorem ribbonMarkovTrace_all {D : Type*} [Category* D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D]
    [RigidCategory (Center D)] [IsFusionCategory ℂ (Center D)] [Fintype (SimpleClass D)]
    (p : PivotalStructure D) (hs : p.IsSpherical) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) {V : D}
    (t : centralInductionObj ℂ V ⟶ centralInductionObj ℂ V) :
    ribbonTrace ℂ r (centralInductionObj ℂ V) t =
      (∑ i : SimpleClass D, pivotalDimension ℂ p i.rep ^ 2) *
      quantumDimension ℂ ((FusionCenter.endCounitSection ℂ V ≫ t.f ≫ endCounit ℂ V) ≫ p.iso.hom.app V) :=
  (InductionTrace.ribbonTrace_eq_underlying p r ht t).trans (markovTrace_all ℂ p hs t)

end CatLib
