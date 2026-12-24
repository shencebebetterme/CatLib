/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:15:26 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceDescent
public import CatLib.TensorCategory.Module.ProjectionNatIso
public import CatLib.TensorCategory.Module.DualRigidity
public import CatLib.TensorCategory.Pivotal.ScalarTrace
public import CatLib.TensorCategory.Pivotal.SphericalQuotient

/-! # Negligible morphisms and nonzero-index tensor functors

Etingof–Ostrik, Proposition 3.20, Lemma 3.21 and Corollary 3.22.
Naturality of the projection formula gives negligibility after applying
the right adjoint. Trace scaling and cancellation of the index give
negligibility in the target. This proof works with an arbitrary right
adjoint and does not require dominance.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] (p : PivotalStructure C) (q : PivotalStructure D)

/-- The dimension of the induced tensor unit, Definition 3.18. -/
def functorIndex (R : D ⥤ C) : k := p.scalarDim k (R.obj (𝟙_ D))

/-- The dimension-scaling hypothesis on the right adjoint, Definition 3.19. -/
def DimensionScaling (R : D ⥤ C) : Prop :=
  ∀ V, p.scalarDim k (R.obj V) = p.functorIndex k R * q.scalarDim k V

variable {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
    (nz : p.functorIndex k R ≠ 0) (sc : p.DimensionScaling k q R)

include a nz sc in
/-- Proposition 3.20(i). The functor preserves dimensions. -/
theorem scalarDim_map (X : C) : q.scalarDim k (F.obj X) = p.scalarDim k X := by
  apply mul_left_cancel₀ nz
  erw [← sc, ← p.scalarDim_iso k ((TensorFunctor.inducedTensorNatIso a).app X)]
  change p.scalarDim k (X ⊗ R.obj (𝟙_ D)) = _
  rw [scalarDim_tensor, mul_comm, functorIndex]

include a in
/-- Naturality identifies the image under the composite with tensoring
the original morphism by the induced unit. -/
theorem induced_negligible {X Y : C} (f : X ⟶ Y)
    (hf : f ∈ (p.cyclicTrace k).radical X Y) :
    R.map (F.map f) ∈ (p.cyclicTrace k).radical _ _ := by
  let e := TensorFunctor.inducedTensorNatIso a
  have nat : f ▷ R.obj (𝟙_ D) ≫ e.hom.app Y = e.hom.app X ≫ R.map (F.map f) :=
    e.hom.naturality f
  have h := (p.cyclicTrace k).sandwich (p.radical_tensor k hf (𝟙 (R.obj (𝟙_ D))))
    (e.inv.app X) (e.hom.app Y)
  rw [tensorHom_id, nat, Iso.inv_hom_id_app_assoc] at h
  exact h

variable [IsAlgClosed k] [F.Linear k]

omit [F.Monoidal] in
include a sc in
/-- Lemma 3.21 for the right adjoint. Its linearity follows from the adjunction. -/
theorem trace_rightAdjoint (V : D) (f : V ⟶ V) :
    (p.scalarTrace k).tr (R.obj V) (R.map f) =
      p.functorIndex k R * (q.scalarTrace k).tr V f := by
  let := a.isRightAdjoint
  let : R.Additive := Functor.additive_of_preserves_binary_products _
  let := ModuleAdjunction.rightAdjoint_kLinear k a
  exact q.scalarTrace_scaling k p R _ sc V f

include a nz sc in
/-- Proposition 3.20(ii). Every negligible morphism maps to a negligible morphism. -/
theorem map_negligible {X Y : C} (f : X ⟶ Y)
    (hf : f ∈ (p.cyclicTrace k).radical X Y) :
    F.map f ∈ (q.cyclicTrace k).radical _ _ := by
  rw [← scalarTrace_radical]
  intro g
  apply (mul_eq_zero.mp ?_).resolve_left nz
  rw [← p.trace_rightAdjoint k q a sc, R.map_comp]
  exact (p.scalarTrace_radical k _).mpr (p.induced_negligible k a f hf) (R.map g)

variable [F.Additive]

/-- The functor of Corollary 3.22 on actual morphism classes. -/
abbrev semisimplifiedFunctor : (p.cyclicTrace k).Quot ⥤ (q.cyclicTrace k).Quot :=
  (p.cyclicTrace k).descendFunctor F (q.cyclicTrace k) (fun _ _ => p.map_negligible k q a nz sc)

/-- The descended functor is strong monoidal on spherical quotients. -/
@[instance_reducible] def semisimplifiedMonoidal (hp : p.IsTraceSpherical) (hq : q.IsTraceSpherical) :
    letI := p.trace_tensorStable k hp
    letI := q.trace_tensorStable k hq
    (p.semisimplifiedFunctor k q a nz sc).Monoidal := by
  letI := p.trace_tensorStable k hp
  letI := q.trace_tensorStable k hq
  infer_instance

end CatLib.PivotalStructure
