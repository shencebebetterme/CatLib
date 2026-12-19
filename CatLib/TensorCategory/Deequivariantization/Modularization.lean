/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:42:34 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.FreeMonodromy
public import CatLib.FusionCategory.Dimension.Dominant

/-! # Modularization by the full Tannakian center -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

section Kernel
variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k D]
    (J : C ⥤ D) [J.Braided] [J.Additive]

/-- Any modularization kills precisely the transparent objects. -/
theorem kernel_iff_transparent (dom : IsDominant J) (nd : IsMugerNondegenerate D) (X : C) :
    IsSumOfTensorUnits (J.obj X) ↔ ∀ Y, Centralizes X Y := by
  let := faithful_of_fusionTensorFunctor k J
  rw [← nd]
  constructor
  · intro h Y
    exact (centralizes_map_iff J X Y).mp (h _ trivial)
  intro h Y _
  obtain ⟨Z,S,i,q,mi,eq⟩ := dom Y
  let W := J.obj X
  let := (tensorLeftAdjunction W Wᘁ).isRightAdjoint
  let := (tensorLeftAdjunction (ᘁW) W).isLeftAdjoint
  have : Mono (J.obj X ◁ i) := (tensorLeft W).map_mono i
  have : Epi (J.obj X ◁ q) := (tensorLeft W).map_epi q
  exact (((centralizes_map_iff J X Z).mpr (h Z)).of_mono_right i).of_epi_right q

end Kernel

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    (F : FDRep k G ⥤ C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
    (central : ∀ V X, Centralizes X (F.obj V))
    (fullCenter : ∀ X, (∀ Y, Centralizes X Y) → F.essImage X)
set_option quotPrecheck false
local notation "A" => (algebra F).X
local notation "J" => (rightModuleMonad (A)).free

omit [IsAlgClosed k] in
theorem dominant_free : IsDominant (J) := by
  intro M
  obtain ⟨r⟩ := RightModules.nonempty_freeRetract (functionAlgebra_connectedEtale F).1.2 M
  exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩

include fullCenter in
/-- A transparent module has transparent carrier. Its free cover is
therefore a sum of tensor units, and the module is a retract of this cover. -/
theorem nondegenerate_modules :
    letI := braidedFusion F central
    IsMugerNondegenerate (Modules F) := by
  let := braidedFusion F central
  let := (functionAlgebra_connectedEtale F).1.1
  let tr : ∀ X : C, Centralizes X (A) := central (FiniteGroupRepresentations.functionAlgebra k G).X
  let := RightModules.braidedOfTransparent (A) tr
  apply (isMugerNondegenerate_iff k).mpr
  intro i h
  have t := (transparent_iff_simple k i.rep).mpr h
  have c (X : C) : Centralizes i.rep.A X :=
    ((RightModules.free_centralizes_iff tr X i.rep).mp (t ((J).obj X) trivial).symm).symm
  obtain ⟨V,⟨e⟩⟩ := fullCenter i.rep.A c
  obtain ⟨q⟩ := RightModules.nonempty_freeRetract (functionAlgebra_connectedEtale F).1.2 i.rep
  apply unitClass_of_isSumOfTensorUnits k
  apply (ClosedSimpleClasses.trivial_property (k := k) _).mp
  exact (ClosedSimpleClasses.trivial k).property.prop_of_mono (q.i ≫ ((J).mapIso e.symm).hom)
    ((ClosedSimpleClasses.trivial_property _).mpr (free_isSumOfTensorUnits F V))

end CatLib.Deequivariantization
