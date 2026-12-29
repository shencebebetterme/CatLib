/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:33:16 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.TensorCategory.Pivotal.DualTrace

/-! # Scalar traces attached to double-dual comparisons

Cyclicity uses naturality alone. A pivotal structure gives the monoidal
specialization, with the usual dimension on identity morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

namespace FusionCenter

/-- The cyclic trace on endomorphisms associated to a natural comparison. -/
def comparisonTrace (p : 𝟭 C ≅ doubleDual C) (X : C) : (X ⟶ X) →ₗ[k] k :=
  (quantumDimensionLinear k X).comp (Linear.rightComp k X (p.hom.app X))

omit [IsAlgClosed k] in
theorem comparisonTrace_cyclic (p : 𝟭 C ≅ doubleDual C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    comparisonTrace k p X (f ≫ g) = comparisonTrace k p Y (g ≫ f) := by
  change (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (leftQuantumTrace ((f ≫ g) ≫ _)) =
    (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (leftQuantumTrace ((g ≫ f) ≫ _))
  rw [Category.assoc, leftQuantumTrace_cyclic f, Category.assoc, ← p.hom.naturality f, Category.assoc]
  rfl

end FusionCenter

/-- The comparison trace of a monoidal double-dual comparison. -/
abbrev pivotalScalarTrace (p : PivotalStructure C) := comparisonTrace k p.iso

omit [IsAlgClosed k] in
theorem pivotalScalarTrace_cyclic (p : PivotalStructure C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    pivotalScalarTrace k p X (f ≫ g) = pivotalScalarTrace k p Y (g ≫ f) :=
  comparisonTrace_cyclic k p.iso f g

omit [IsAlgClosed k] in
theorem pivotalScalarTrace_id (p : PivotalStructure C) (X : C) :
    pivotalScalarTrace k p X (𝟙 X) = pivotalDimension k p X := by
  change quantumDimension k (𝟙 X ≫ p.iso.hom.app X) = _
  rw [Category.id_comp]
  rfl

omit [IsAlgClosed k] in
theorem pivotalScalarTrace_retract (p : PivotalStructure C) {X Y : C} (v : Retract Y X) :
    pivotalScalarTrace k p X (v.r ≫ v.i) = pivotalDimension k p Y := by
  rw [pivotalScalarTrace_cyclic,v.retract,pivotalScalarTrace_id]

end CatLib
