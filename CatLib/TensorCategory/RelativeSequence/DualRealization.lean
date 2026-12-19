/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:34:05 +08:00
-/
module

public import CatLib.TensorCategory.Resize
public import CatLib.TensorCategory.RelativeSequence.DualModel
public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.TensorCategory.Module.RestrictAction

/-! # Construction of the tensor model and its evaluation action for a relative dual -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.DualModel
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false

variable {k : Type l} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [FiniteTensorCategory k C] {L : Type w} [Category.{v} L] [Abelian L] [Linear k L]
    [FiniteAbelianCategory k L] [MonoidalLeftAction C L] [LinearModuleCategory C L k]

local notation "A" => DualModuleCategory C L k

/-- A single nonzero evaluation is faithful. In particular the morphisms
of the dual live up to equivalence in the hom universe of L. -/
theorem locallySmall (ex : IsExactModuleAction C L)
    (ind : IsIndecomposableModuleCategory k C L) (nz : ∃ x : L, ¬ IsZero x) :
    LocallySmall.{v} (A) := by
  obtain ⟨x,hx⟩ := nz
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
  let : Nonempty (SimpleClass L) := ⟨s⟩
  let ft := finiteTensorOfExact k ex ind
  let : RigidCategory (A) := ft.toFiniteMultitensorCategory.toMultitensorCategory.rigid
  let : LinearModuleCategory (A) L k := DualModuleCategory.linearModuleCategory k ex
  let := RingCategory.simpleUnit (C := A) k
  let : (actionRight (A) x).Additive := Functor.additive_of_preserves_binary_products _
  let : (actionRight (A) x).Faithful := faithful_of_detects_zero (actionRight (A) x)
    (actionRight_detects_zero (C := A) x hx)
  exact locallySmall_of_faithful (actionRight (A) x)

/-- Realize the dual at the required hom level and transport its
evaluation action, with exactness and the pointwise identifications. -/
theorem exists_evaluation (ex : IsExactModuleAction C L)
    (ind : IsIndecomposableModuleCategory k C L) (nz : ∃ x : L, ¬ IsZero x) :
    ∃ (D : Type (max u v w)) (_ : Category.{v} D) (_ : FiniteTensorCategory k D)
      (d : DualModel k C L D) (_ : MonoidalLeftAction D L) (_ : LinearModuleCategory D L k),
      IsExactModuleAction D L ∧ TransitiveAction D L ∧ IsIndecomposableModuleCategory k D L ∧
      ∀ (X : D) (x : L), Nonempty (X ⊙ₗ x ≅ (d.equiv.functor.obj X).unmop.obj.toFunctor.obj x) := by
  let := locallySmall ex ind nz
  obtain ⟨x,hx⟩ := nz
  obtain ⟨s,_,_⟩ := (LocallyFinite.finite_length (k := k) x).exists_epi_simple hx
  let : Nonempty (SimpleClass L) := ⟨s⟩
  let ft := finiteTensorOfExact k ex ind
  let : RigidCategory (A) := ft.toFiniteMultitensorCategory.toMultitensorCategory.rigid
  let : LinearModuleCategory (A) L k := DualModuleCategory.linearModuleCategory k ex
  obtain ⟨D,c,f,r,add,lin,⟨mon⟩⟩ := resize.{v} k (A)
  let d : DualModel k C L D := ⟨r,mon,add,lin⟩
  let := RestrictAction.action r.functor L
  let := RestrictAction.linear r.functor (M := L) k
  have tr := d.transitive ex (fun X y => ⟨Iso.refl _⟩)
  exact ⟨D,c,f,d,inferInstance,inferInstance,RestrictAction.exact r.functor
    (DualModuleCategory.isExactModuleAction k ex),tr,tr.indecomposable k,fun X y => ⟨Iso.refl _⟩⟩

end CatLib.RelativeSequence.DualModel
