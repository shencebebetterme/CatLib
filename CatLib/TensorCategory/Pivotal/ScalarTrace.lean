/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:14:43 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.Character
public import CatLib.TensorCategory.Pivotal.TraceIdeal
public import CatLib.CategoryTheory.Linear.TraceScaling

/-! # Scalar pivotal traces and dimension scaling

For a tensor category, `End(𝟙)` is canonically the ground field. We use
this identification to compare traces and dimensions across categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [TensorCategory k C]
    (p : PivotalStructure C)

/-- Pivotal trace read as an element of the ground field. -/
def scalarTrace : CyclicTrace k C k where
  tr X := ((TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearMap.comp
    End.linearEquiv.symm.toLinearMap).comp ((p.cyclicTrace k).tr X)
  cyclic f g := by
    simp only [LinearMap.comp_apply, (p.cyclicTrace k).cyclic f g]

/-- Scalar pivotal dimension, without any finiteness assumption on simple classes. -/
def scalarDim (X : C) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (p.dim X)

theorem scalarTrace_eq_zero {X : C} (f : X ⟶ X) :
    (p.scalarTrace k).tr X f = 0 ↔ p.leftTrace f = 0 := by
  change (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (End.of (p.leftTrace f)) = 0 ↔ _
  rw [map_eq_zero_iff _ (AlgEquiv.injective _), End.ext_iff]
  rfl

theorem scalarTrace_radical {X Y : C} (f : X ⟶ Y) :
    f ∈ (p.scalarTrace k).radical X Y ↔ f ∈ (p.cyclicTrace k).radical X Y :=
  forall_congr' fun g => p.scalarTrace_eq_zero k (f ≫ g)

@[simp] theorem scalarTrace_id (X : C) : (p.scalarTrace k).tr X (𝟙 X) = p.scalarDim k X := by
  change (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (End.of (p.leftTrace (𝟙 X))) = _
  rw [leftTrace_id]
  rfl

theorem scalarDim_iso {X Y : C} (e : X ≅ Y) : p.scalarDim k X = p.scalarDim k Y := by
  rw [scalarDim, scalarDim, pivotalDimension_iso p e]

theorem scalarDim_tensor (X Y : C) :
    p.scalarDim k (X ⊗ Y) = p.scalarDim k X * p.scalarDim k Y := by
  rw [scalarDim, scalarDim, scalarDim, p.dim_tensor k, map_mul]

variable [IsAlgClosed k] [Category* D] [TensorCategory k D] (q : PivotalStructure D)

/-- Etingof–Ostrik 3.21. Dimension scaling implies trace scaling for
every linear functor between tensor categories. -/
theorem scalarTrace_scaling (F : C ⥤ D) [F.Additive] [F.Linear k] (a : k)
    (h : ∀ X : C, q.scalarDim k (F.obj X) = a * p.scalarDim k X) (X : C) (f : X ⟶ X) :
    (q.scalarTrace k).tr (F.obj X) (F.map f) = a * (p.scalarTrace k).tr X f := by
  exact (p.scalarTrace k).trace_scaling_abelian (q.scalarTrace k) F a
    (fun Y => by rw [scalarTrace_id, scalarTrace_id, smul_eq_mul, h]) X f

end CatLib.PivotalStructure
