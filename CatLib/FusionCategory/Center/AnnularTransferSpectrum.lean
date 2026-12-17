/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:52:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.AnnularTransfer
public import CatLib.FusionCategory.Center.MultiplicityTrace

/-! # The annular transfer trace in the central simple basis -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  (p : PivotalStructure C)

/-- Ordinary trace on a transferred multiplicity space is the trace of the
induced endomorphism on the corresponding central Hom space. -/
theorem annularTransferEnd_multiplicity_trace {V X : C} (K : X ⊗ V ⟶ V ⊗ X) (B : Center C) :
    LinearMap.trace ℂ _ (Linear.rightComp ℂ B (annularTransferEnd ℂ p K)) =
      LinearMap.trace ℂ _ (annularTransferLinear ℂ p K B) := by
  let a := (inductionAdjunction (C:=C) ℂ).2
  let e := adjointHomLinearEquiv ℂ a B V
  let F := Linear.rightComp ℂ B (annularTransferEnd ℂ p K)
  have comp (u : B ⟶ centralInductionObj ℂ V) :
      e (F u) = annularTransferLinear ℂ p K B (e u) := by
    change (u ≫ annularTransferEnd ℂ p K).f ≫ a.counit.app V = annularTransfer p K B (u.f ≫ a.counit.app V)
    have c : a.counit.app V = endCounit ℂ V := by
      change 𝟙 _ ≫ endCounit ℂ V = _
      rw [Category.id_comp]
    rw [c]
    exact annularTransferEnd_adjunction ℂ p K B u
  have conj : e.conj F = annularTransferLinear ℂ p K B := by
    ext u
    exact (comp (e.symm u)).trans (congrArg (annularTransferLinear ℂ p K B) (e.apply_symm_apply u))
  rw [←conj]
  exact (LinearMap.trace_conj' (R:=ℂ) F e).symm

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)

include ht in
/-- Cutting the trace of a monodromy loop composed with an arbitrary annular
test along the induced strand weights the transfer traces by the Hopf matrix. -/
theorem induction_loop_annularTransfer_spectrum (V X : C) (K : X ⊗ V ⟶ V ⊗ X)
    (i : SimpleClass (Center C)) :
    ribbonTrace ℂ r (centralInductionObj ℂ V)
      (monodromyLoop p (centralInductionObj ℂ V) i.rep ≫ annularTransferEnd ℂ p K) =
      ∑ b : SimpleClass (Center C), r.sMatrix ℂ i b *
        LinearMap.trace ℂ _ (annularTransferLinear ℂ p K b.rep) := by
  let Z := centralInductionObj ℂ V
  let P := monodromyLoop p Z i.rep
  let F := annularTransferEnd ℂ p K
  rw [ribbonTrace_eq_sum_multiplicity_trace]
  apply Finset.sum_congr rfl
  intro b _
  let c := r.sMatrix ℂ i b / ribbonSimpleDimension r b
  have scalar : Linear.rightComp ℂ b.rep (P ≫ F) = c • Linear.rightComp ℂ b.rep F := by
    apply LinearMap.ext
    intro x
    change x ≫ (P ≫ F) = c • (x ≫ F)
    have natural := (monodromyLoopNat p i.rep).naturality x
    change x ≫ P = monodromyLoop p b.rep i.rep ≫ x at natural
    rw [←Category.assoc,natural,monodromyLoop_simple_scalar p r ht,Linear.smul_comp,Category.id_comp,
      Linear.smul_comp]
  rw [ribbonTrace_id_eq_ribbonSimpleDimension, scalar, map_smul, smul_eq_mul, ← mul_assoc,
    show ribbonSimpleDimension r b * c = r.sMatrix ℂ i b from
      mul_div_cancel₀ _ (ribbonSimpleDimension_ne_zero r b)]
  rw [show F = annularTransferEnd ℂ p K from rfl,annularTransferEnd_multiplicity_trace]

end CatLib.FusionCenter
