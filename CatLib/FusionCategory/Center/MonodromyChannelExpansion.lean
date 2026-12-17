/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:37:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.InverseTwistMonodromy
public import CatLib.FusionCategory.Center.MonodromyEndEvaluation
public import CatLib.FusionCategory.Center.InductionMarkovTraceAll
public import CatLib.FusionCategory.Indicators.HigherIndicatorUnitFamily

/-! # Channel expansion of a crossing on central induction

Cutting a central monodromy loop on `I(V)` produces a morphism
`V ⊗ X ⟶ X ⊗ V`. A simple resolution of `I(V)` expands that morphism
in central crossings with their Hopf-link eigenvalues.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)]
local notation "L" => SimpleClass (Center C)
variable (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

omit [Fintype (SimpleClass C)] in
include ht in
/-- A closed simple loop acts on a central simple by the Hopf matrix entry
divided by the ribbon dimension of the encircled simple. -/
theorem monodromyLoop_simple_scalar (i b : L) :
    monodromyLoop p b.rep i.rep = (r.sMatrix ℂ i b / ribbonSimpleDimension r b) • 𝟙 b.rep := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (monodromyLoop p b.rep i.rep)
  have tr : ribbonTrace ℂ r b.rep (monodromyLoop p b.rep i.rep) = r.sMatrix ℂ i b := by
    rw [sMatrix_swap r i b, InducedUnit.sMatrix_eq_loopTrace p r ht,
      InductionTrace.ribbonTrace_eq_underlying p r ht]
    rfl
  rw [← hc, map_smul, smul_eq_mul] at tr
  rw [← hc, ← tr, ribbonTrace_id_eq_ribbonSimpleDimension,
    mul_div_cancel_right₀ _ (ribbonSimpleDimension_ne_zero r b)]

omit [IsFusionCategory ℂ (Center C)] in
/-- Evaluation of a central inclusion into the induction end recovers its
half-braiding followed by the adjoint at the inducing object. -/
theorem centralInclusion_evaluation {V : C} {B : Center C} (u : B ⟶ centralInductionObj ℂ V)
    (X : C) :
    u.f ▷ X ≫ (endEvaluation ℂ V).app X = (B.2.β X).hom ≫ X ◁ (u.f ≫ endCounit ℂ V) := by
  let Z := centralInductionObj ℂ V
  have ev := crossing_endCounit ℂ Z.2 (endCrossing_evaluation ℂ V) X
  rw [← ev, ← Category.assoc, u.comm, Category.assoc, ← whiskerLeft_comp]

include ht in
/-- Before taking its trace, the cut loop is the sum of the half-braidings
of the central simple summands, weighted by their monodromy scalars. -/
theorem monodromyLoop_channelExpansion (i : L) (V X : C) {J : Type*} [Fintype J]
    (B : J → L) (u : ∀ j, (B j).rep ⟶ centralInductionObj ℂ V)
    (v : ∀ j, centralInductionObj ℂ V ⟶ (B j).rep)
    (total : ∑ j, v j ≫ u j = 𝟙 (centralInductionObj ℂ V)) :
    (inductionEndEquiv ℂ V V (endCounitSection ℂ V ≫
      (monodromyLoop p (centralInductionObj ℂ V) i.rep).f)).app X =
      ∑ j, (r.sMatrix ℂ i (B j) / ribbonSimpleDimension r (B j)) •
        ((endCounitSection ℂ V ≫ (v j).f) ▷ X ≫ ((B j).rep.2.β X).hom ≫
          X ◁ ((u j).f ≫ endCounit ℂ V)) := by
  let Z := centralInductionObj ℂ V
  let P := monodromyLoop p Z i.rep
  let c j := r.sMatrix ℂ i (B j) / ribbonSimpleDimension r (B j)
  have channel (j : J) : u j ≫ P = c j • u j := by
    have h := (monodromyLoopNat p i.rep).naturality (u j)
    change u j ≫ P = monodromyLoop p (B j).rep i.rep ≫ u j at h
    rw [h, monodromyLoop_simple_scalar p r ht i (B j), Linear.smul_comp, Category.id_comp]
  have spec : P = ∑ j, c j • (v j ≫ u j) := by
    calc
      P = (∑ j, v j ≫ u j) ≫ P := by rw [total, Category.id_comp]
      _ = _ := by simp only [Preadditive.sum_comp, Category.assoc, channel, Linear.comp_smul]
  have under : P.f = ∑ j, c j • ((v j).f ≫ (u j).f) := by
    have h := congrArg (fun f => (Center.forget C).map f) spec
    rw [Functor.map_sum] at h
    refine h.trans (Finset.sum_congr rfl (fun j _ => ?_))
    rw [Functor.map_smul, Functor.map_comp]
    rfl
  rw [inductionEndEquiv_app, under]
  simp only [Preadditive.comp_sum, Linear.comp_smul, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Linear.smul_comp]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [comp_whiskerRight, Category.assoc, centralInclusion_evaluation]

include ht in
/-- The crossings obtained from the two cuts of a loop agree as morphisms
`V ⊗ X ⟶ X ⊗ V`. One cut resolves the central channels of `I(V)`; the
other resolves the unit channel of `i ⊗ X`. Both frames exist for every
choice of the two objects. -/
theorem exists_crossing_channel_exchange (i : L) (V X : C) :
    let W := i.rep
    let D := (Wᘁ : Center C)
    ∃ (n : ℕ) (B : Fin n → L)
      (u : ∀ j, (B j).rep ⟶ centralInductionObj ℂ V)
      (v : ∀ j, centralInductionObj ℂ V ⟶ (B j).rep)
      (m : ℕ) (a : Fin m → (𝟙_ C ⟶ W.1 ⊗ X)) (b : Fin m → (W.1 ⊗ X ⟶ 𝟙_ C)),
      (∑ j, v j ≫ u j = 𝟙 _) ∧
      (∀ f : 𝟙_ C ⟶ W.1 ⊗ X, ∑ j, (f ≫ b j) ≫ a j = f) ∧
      (∑ j, (r.sMatrix ℂ i (B j) / ribbonSimpleDimension r (B j)) •
        ((endCounitSection ℂ V ≫ (v j).f) ▷ X ≫ ((B j).rep.2.β X).hom ≫
          X ◁ ((u j).f ≫ endCounit ℂ V))) =
        𝟙 (V ⊗ X) ⊗≫ (V ◁ η_ W.1 (W.1ᘁ : C)) ▷ X ⊗≫ V ◁ (W.1 ◁ (D.2.β X).hom) ⊗≫
          (∑ j, V ◁ b j ≫ (ρ_ V).hom ≫ (λ_ V).inv ≫ a j ▷ V) ▷ D.1 ⊗≫
          (W.2.β (X ⊗ V)).hom ▷ D.1 ⊗≫ (X ⊗ V) ◁ pivotalCap p W.1 ⊗≫ 𝟙 _ := by
  intro W D
  classical
  obtain ⟨n, B, ⟨e⟩⟩ := exists_rep_decomposition ℂ (centralInductionObj ℂ V)
  let u j := biproduct.ι (fun l => (B l).rep) j ≫ e.inv
  let v j := e.hom ≫ biproduct.π (fun l => (B l).rep) j
  have total : ∑ j, v j ≫ u j = 𝟙 _ := by
    simp only [v, u, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π _ _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  obtain ⟨m, a, b, frame, family⟩ := unitFamily_resolution ℂ (W.1 ⊗ X)
  refine ⟨n, B, u, v, m, a, b, total, frame, ?_⟩
  rw [← monodromyLoop_channelExpansion p r ht i V X B u v total]
  have h := monodromyLoop_unitFamily ℂ p W V X
  simp only [endFamilyComponent, family] at h
  exact h

include ht in
/-- The ordinary trace pairing of two maps adjoint to central channels of
induction is the central ribbon trace divided by the global dimension. -/
theorem induction_channel_trace_pairing (hs : p.IsSpherical) {V : C} {B : Center C}
    (u : B ⟶ centralInductionObj ℂ V) (v : centralInductionObj ℂ V ⟶ B) :
    (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) *
      quantumDimension ℂ (((endCounitSection ℂ V ≫ v.f) ≫ (u.f ≫ endCounit ℂ V)) ≫
        p.iso.hom.app V) = ribbonTrace ℂ r B (u ≫ v) := by
  have h := ribbonMarkovTrace_all p hs r ht (v ≫ u)
  rw [InductionTrace.ribbonTrace_eq_underlying p r ht] at h ⊢
  simp only [Center.comp_f, Category.assoc] at h ⊢
  rw [← h]
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace (v.f ≫ u.f ≫ p.iso.hom.app _) =
    leftQuantumTrace (u.f ≫ v.f ≫ p.iso.hom.app _)
  have hn : v.f ≫ p.iso.hom.app B.1 =
      p.iso.hom.app ((endPresentation ℂ).obj V) ≫ (doubleDual C).map v.f :=
    p.iso.hom.naturality v.f
  rw [leftQuantumTrace_cyclic, Category.assoc, ← hn]

include ht in
/-- On a simple inducing object the two adjoint channel maps compose to
the precise spherical trace factor of their central composition. -/
theorem induction_simple_channel_pairing (hs : p.IsSpherical) {V : C} [Simple V] (i : L)
    (u : i.rep ⟶ centralInductionObj ℂ V) (v : centralInductionObj ℂ V ⟶ i.rep)
    (a : ℂ) (huv : u ≫ v = a • 𝟙 i.rep) :
    (endCounitSection ℂ V ≫ v.f) ≫ (u.f ≫ endCounit ℂ V) =
      (a * ribbonSimpleDimension r i /
        ((∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) * pivotalDimension ℂ p V)) • 𝟙 V := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ
    ((endCounitSection ℂ V ≫ v.f) ≫ (u.f ≫ endCounit ℂ V))
  have h := induction_channel_trace_pairing p r ht hs u v
  rw [huv, map_smul, smul_eq_mul, ribbonTrace_id_eq_ribbonSimpleDimension,
    ← hc, Linear.smul_comp, Category.id_comp,
    ← quantumDimensionLinear_apply, map_smul, smul_eq_mul] at h
  rw [← hc]
  congr 1
  have hn : pivotalDimension ℂ p V ≠ 0 :=
    simple_quantumDimension_ne_zero (X := V) ℂ (p.iso.app V)
  apply (eq_div_iff (mul_ne_zero (sphericalGlobalDimension_ne_zero p hs) hn)).mpr
  change (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep ^ 2) *
    (c * pivotalDimension ℂ p V) = a * ribbonSimpleDimension r i at h
  rw [← h]
  ring

end CatLib.FusionCenter
