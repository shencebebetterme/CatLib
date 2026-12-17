/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:41:41 +08:00
-/
module

public import CatLib.FusionCategory.ProjectiveCentralizer
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Grading.TensorSupport

/-! # The centralizer of an adjoint subcategory (EGNO 8.22.6–7) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
private theorem centralizes_iff_single (X Y : C) :
    (centralizerClasses k (fun Z => Z = X)).property Y ↔ Centralizes X Y := by
  rw [centralizerClasses_property]
  exact ⟨fun h => (h X rfl).symm, fun h Z e => e ▸ h.symm⟩

/-- It suffices to check commutation with the simple objects of a fusion subcategory. -/
theorem braidedCentralizer_iff_simples (S : ClosedSimpleClasses k C) (X : C) :
    braidedCentralizer S.property X ↔ ∀ Y : C, Simple Y → S.property Y → Centralizes X Y := by
  refine ⟨fun h Y _ hy => h Y hy, fun h Y hY => (centralizes_iff_single (k := k) X Y).mp ?_⟩
  intro i hi
  exact ((centralizerClasses k (fun Z => Z = X)).simple_rep i).mp
    ((centralizes_iff_single X i.rep).mpr (h i.rep inferInstance ((S.simple_rep i).mpr (hY i hi))))

/-- Centralizing a tensor Serre closure is equivalent to centralizing its generators. -/
theorem braidedCentralizer_tensorSerreClosure (P : ObjectProperty C) :
    braidedCentralizer (tensorSerreClosure P) = braidedCentralizer P := by
  funext X
  apply propext
  constructor
  · exact fun h Y hy => h Y (fun _ _ _ gen => gen Y hy)
  · intro h Y hy
    let T := centralizerClasses k (fun Z => Z = X)
    apply (centralizes_iff_single (k := k) X Y).mp
    exact hy T.property T.isTensor (T.isTensor.serre k) (fun V hv => (centralizes_iff_single X V).mpr (h V hv))

private theorem centralizes_adjoint_iff (S : ClosedSimpleClasses k C) (X : C) :
    braidedCentralizer (adjointSubcategory S.property) X ↔
      ∀ Y : C, Simple Y → S.property Y → Centralizes X (Y ⊗ (Yᘁ : C)) := by
  unfold adjointSubcategory
  rw [braidedCentralizer_tensorSerreClosure (k := k)]
  constructor
  · exact fun h Y hY hy => h _ ⟨Y,hy,hY,⟨Iso.refl _⟩⟩
  · rintro h Z ⟨Y,hy,hY,⟨e⟩⟩
    exact (centralizes_iff_single (k := k) X Z).mp
      ((centralizerClasses k (fun U => U = X)).property.prop_of_iso e.symm
        ((centralizes_iff_single X _).mpr (h Y hY hy)))

private theorem simple_adjoint_test (S : ClosedSimpleClasses k C) (X : C) [Simple X] :
    braidedCentralizer (adjointSubcategory S.property) X ↔ braidedCentralizer S.property (X ⊗ (Xᘁ : C)) := by
  rw [centralizes_adjoint_iff, braidedCentralizer_iff_simples]
  constructor <;> intro h Y hY hYS
  · exact (projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y).2.mp
      ((projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y).1.mpr (h Y hY hYS))
  · exact (projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y).1.mp
      ((projectivelyCentralizes_iff_centralizes_adjoint (k := k) X Y).2.mpr (h Y hY hYS))

/-- EGNO 8.22.6. The centralizer of the adjoint subcategory is the commutator of the centralizer. -/
theorem braidedCentralizer_adjoint_eq_commutator (S : ClosedSimpleClasses k C) :
    braidedCentralizer (adjointSubcategory S.property) = commutatorSubcategory (braidedCentralizer S.property) := by
  let D := centralizerClasses k (adjointSubcategory S.property)
  have eq : D.property = braidedCentralizer (adjointSubcategory S.property) := centralizerClasses_property ..
  rw [← eq]
  apply le_antisymm
  · intro X hX
    let P := commutatorSubcategory (braidedCentralizer S.property)
    have hp : IsTensorSubcategory P := tensorSerreClosure_isTensor _
    apply (hp.iff_support k X).mpr
    intro i hi
    have hc := (simple_adjoint_test S i.rep).mp ((congrFun eq i.rep).mp ((D.simple_rep _).mpr (hX i hi)))
    exact fun _ _ _ gen => gen _ ⟨inferInstance, hc⟩
  · intro X hX
    exact hX D.property D.isTensor (D.isTensor.serre k) (fun Y ⟨_,hy⟩ =>
      (congrFun eq Y).mpr ((simple_adjoint_test S Y).mpr hy))

/-- The same full fusion subcategory consists of the objects projectively centralizing `S`. -/
theorem braidedCentralizer_adjoint_eq_projective (S : ClosedSimpleClasses k C) :
    braidedCentralizer (adjointSubcategory S.property) = projectiveCentralizer k S.property := by
  let D := centralizerClasses k (adjointSubcategory S.property)
  have eq : D.property = braidedCentralizer (adjointSubcategory S.property) := centralizerClasses_property ..
  funext X
  apply propext
  constructor
  · intro hx Y hY A B _ _ i j hi hj
    have hA := D.property.prop_of_mono i ((congrFun eq X).mpr hx)
    exact (hasScalarDoubleBraiding_iff_centralizes_tensor_dual A B).mpr
      ((centralizes_adjoint_iff S A).mp ((congrFun eq A).mp hA) B inferInstance (S.property.prop_of_mono j hY))
  · intro hx
    apply (congrFun eq X).mp
    intro i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    apply (D.simple_rep _).mp
    apply (congrFun eq _).mpr
    intro V hV
    apply (centralizes_adjoint_iff S i.rep).mpr _ V hV
    intro Y _ hy
    exact (hasScalarDoubleBraiding_iff_centralizes_tensor_dual i.rep Y).mp
      (hx Y hy i.rep Y f (𝟙 _) inferInstance inferInstance)

end CatLib

