/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:46:13 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.BraidedRecovery
public import CatLib.FusionCategory.Grading.TransparentStabilizer

/-! # Modularization and braided recovery for Tannakian Müger centers -/

@[expose] public section
noncomputable section
namespace CatLib.Deequivariantization
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

open FiniteGroupRepresentations ClosedSimpleClasses
attribute [local instance] ClosedSimpleClasses.fusionCategory
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type v} [Category.{u} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses k C).centralizer
set_option backward.isDefEq.respectTransparency false

/-- The full representation category presenting the transparent objects. -/
theorem full_representation (tan : letI := (Z).symmetryOfTransparent le_rfl
    IsTannakian k (Z).Category) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (F : FDRep k G ⥤ C)
      (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k) (_ : F.Full) (_ : F.Faithful),
      (∀ V X, Centralizes X (F.obj V)) ∧ (∀ X, (∀ Y, Centralizes X Y) → F.essImage X) ∧
      (Nat.card G : ℝ) = (Z).fpDim := by
  let := (Z).symmetryOfTransparent le_rfl
  obtain ⟨G,group,finite,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k (Z).Category).mp tan
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure k G
  let F := E.symm.equiv.functor ⋙ (Z).property.ι
  refine ⟨G,group,inferInstance,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,?_,?_,?_⟩
  · intro V X
    have h : (Z).property (F.obj V) := (E.symm.equiv.functor.obj V).property
    rw [centralizer,centralizerClasses_property,property_top] at h
    exact (h X trivial).symm
  · intro X h
    have c : (Z).property X := by
      rw [centralizer,centralizerClasses_property,property_top]
      exact fun Y _ => h Y
    let W : (Z).Category := ⟨X,c⟩
    exact ⟨E.equiv.functor.obj W,⟨(Z).property.ι.mapIso (E.equiv.unitIso.app W).symm⟩⟩
  · rw [fpDim,fusionGlobalFPDim_equivalence k E.equiv,FiniteGroupRepresentations.globalFPDim]

/-- A dominant braided tensor functor to a nondegenerate target, with
kernel the full Müger center, given by forgetting a braided group action. -/
theorem modularize (tan : letI := (Z).symmetryOfTransparent le_rfl
    IsTannakian k (Z).Category) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G)
      (D : Type (max u v)) (_ : Category.{u} D) (_ : BraidedFusionCategory k D)
      (J : C ⥤ D) (_ : J.Braided) (_ : J.Additive) (_ : J.Linear k) (_ : J.Faithful),
      IsMugerNondegenerate D ∧ IsDominant J ∧ Recovered k G J ∧
      (∃ (F : FDRep k G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
        (_ : F.Full) (_ : F.Faithful), (∀ V X, Centralizes X (F.obj V)) ∧
          (∀ X, (∀ Y, Centralizes X Y) → F.essImage X)) ∧
      (∀ X, IsSumOfTensorUnits (J.obj X) ↔ ∀ Y, Centralizes X Y) ∧
      (Nat.card G : ℝ) = (Z).fpDim ∧
      fusionGlobalFPDim (C := D) k = fusionGlobalFPDim (C := C) k / Nat.card G := by
  obtain ⟨G,gr,fg,F,b,a,l,f,i,c,t,n⟩ := full_representation tan
  let := braidedFusion F c
  let J := (rightModuleMonad (algebra F).X).free
  let : J.Braided := quotientBraided F c
  let := faithful_of_fusionTensorFunctor k J
  have nd := nondegenerate_modules F c t
  refine ⟨G,gr,fg,Modules F,inferInstance,inferInstance,J,inferInstance,inferInstance,?_,
    inferInstance,nd,dominant_free F,recovered F c,⟨F,b,a,l,f,i,c,t⟩,
    kernel_iff_transparent J (dominant_free F) nd,n,dim_modules F c⟩
  exact ⟨fun f r => Monad.Algebra.Hom.ext (MonoidalLinear.smul_whiskerRight r f (algebra F).X)⟩

end CatLib.Deequivariantization
