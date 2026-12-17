/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.DualTrace
public import CatLib.FusionCategory.Center.TraceDimension

/-! # Quantum dimensions and simple decompositions -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.FusionCenter

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RigidCategory C]

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem naturalDimension_decomposition (p : 𝟭 C ≅ doubleDual C)
    {X : C} {ι : Type*} [Fintype ι] {V : ι → C} (e : X ≅ ⨁ V) :
    leftQuantumTrace (p.hom.app X) = ∑ j, leftQuantumTrace (p.hom.app (V j)) := by
  let inc (j : ι) := biproduct.ι V j ≫ e.inv
  let pr (j : ι) := e.hom ≫ biproduct.π V j
  have spl (j) : inc j ≫ pr j = 𝟙 _ := by simp [inc, pr]
  have total : ∑ j, pr j ≫ inc j = 𝟙 X := by
    simp only [inc, pr, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have decomp : p.hom.app X = ∑ j, pr j ≫ inc j ≫ p.hom.app X := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, total]
    simp
  change leftQuantumTrace (p.hom.app X) = _
  rw [decomp]
  have tsum (f : ι → (X ⟶ (doubleDual C).obj X)) :
      leftQuantumTrace (∑ j, f j) = ∑ j, leftQuantumTrace (f j) := by
    apply End.ext
    simp [leftQuantumTrace, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  rw [tsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [leftQuantumTrace_cyclic, Category.assoc, ← p.hom.naturality (pr j), ← Category.assoc]
  change leftQuantumTrace ((inc j ≫ pr j) ≫ p.hom.app (V j)) = _
  rw [spl, Category.id_comp]

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [IsFusionCategory k C]
  [Fintype (SimpleClass C)]

/-- The scalar quantum trace of a morphism into the double dual. -/
def quantumDimension {X : C} (f : X ⟶ (doubleDual C).obj X) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (leftQuantumTrace f)

/-- Pivotal dimension as a scalar in the ground field. -/
def pivotalDimension (p : PivotalStructure C) (X : C) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (p.dim X)

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
/-- The pivotal dimension of a finite biproduct is the sum of the dimensions. -/
theorem pivotalDimension_biproduct (p : PivotalStructure C) {ι : Type*} [Fintype ι] (V : ι → C) :
    pivotalDimension k p (⨁ V) = ∑ j, pivotalDimension k p (V j) := by
  unfold pivotalDimension
  change (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (leftQuantumTrace (p.iso.hom.app (⨁ V))) = _
  rw [naturalDimension_decomposition p.iso (Iso.refl (⨁ V)), map_sum]
  rfl

/-- Each occurrence of a simple contributes its pivotal dimension. -/
theorem quantumDimension_natural_sum (p : 𝟭 C ≅ doubleDual C) (X : C) :
    quantumDimension k (p.hom.app X) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * quantumDimension k (p.hom.app i.rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  rw [← sum_simple_weights k e]
  unfold quantumDimension
  rw [naturalDimension_decomposition p e, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  let u := (SimpleClass.repOfIso (V j)).symm
  have he : p.hom.app (V j) = u.hom ≫ u.inv ≫ p.hom.app (V j) := by simp [u]
  apply congrArg
  rw [he, leftQuantumTrace_cyclic, Category.assoc, ← p.hom.naturality u.hom]
  simp [u]

/-- On a pivotal category the natural trace sum gives the usual pivotal dimension. -/
theorem pivotalDimension_sum_simples (p : PivotalStructure C) (X : C) :
    pivotalDimension k p X = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ X) : k) * pivotalDimension k p i.rep :=
  quantumDimension_natural_sum k p.iso X

end CatLib.FusionCenter
