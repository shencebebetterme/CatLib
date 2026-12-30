/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:16 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointModels
public import CatLib.Classification.RankFive.Modular.AdjointTensor
public import CatLib.FusionCategory.Unitarity.Forms.DualConjugation

/-! # Conjugate-linear duality for the adjoint A₂ category

Complex conjugation inverts the twist parameter. The marked tensor
classification identifies that conjugate with the original category
after exchanging the two dual simple labels. The inverse of right
duality then produces forms on all simple representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory MonoidalCategory FusionCenter FusionTable TensorCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096

universe u v

private theorem dual_marked (M N : RibbonRealization.{u,v,0} ℂ laws)
    (eq : twistScalar ℂ M.ribbon (M.labels 3) = (twistScalar ℂ N.ribbon (N.labels 3))⁻¹) :
    ∃ E : M.C ⥤ N.C, Nonempty E.Monoidal ∧ E.Additive ∧
      (∀ {X Y : M.C} (z : ℂ) (f : X ⟶ Y), E.map (z • f) = z • E.map f) ∧
      ∀ i, Nonempty (E.obj (M.labels i).rep ≅ ((N.labels i).repᘁ : N.C)) := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  let := BraidedFusionCategory.ofExisting ℂ N.C
  let τ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
  have duality : ∀ i, τ i = RankFive.dual .adjointSU3Level4 i := by decide
  have table : categoryTable ℂ (τ.trans N.labels) = rule := by
    funext i j k
    change categoryTable ℂ N.labels (τ i) (τ j) (τ k) = _
    rw [N.table_eq]
    exact (by decide : ∀ i j k, rule (τ i) (τ j) (τ k) = rule i j k) i j k
  have dim : globalDim ℂ M.C = globalDim ℂ N.C := by
    apply (global_dimension_eq_iff M.table_eq table M.ribbon N.ribbon).mpr
    right
    change _ = (twistScalar ℂ N.ribbon (N.labels 4))⁻¹
    rw [twist_four N.table_eq,eq]
  obtain ⟨F,lin,⟨mon⟩,labels⟩ := marked_tensor M.table_eq table dim
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨F.functor,⟨mon⟩,inferInstance,fun z f => F.functor.map_smul z f,?_⟩
  intro i
  have h : SimpleClass.mapEquivalence F.functor (M.labels i) =
      fusionDualClass ℂ (N.labels i) :=
    (labels i).trans ((congrArg N.labels (duality i)).trans
      ((laws.simple_labels ℂ N.labels N.table_eq).2 i))
  exact ⟨(SimpleClass.mapRepIso F.functor (M.labels i)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep h) ≪≫ fusionDualClassRepIso ℂ (N.labels i)⟩

/-- A conjugate-linear contravariant tensor functor fixing every simple
class of the given model. No positivity is used in this construction. -/
theorem simple_forms (M : RibbonRealization.{u,v,0} ℂ laws) :
    ∃ D : ContravariantTensor M.C, Nonempty D.SimpleForms := by
  let := BraidedFusionCategory.ofExisting ℂ M.C
  let := Fintype.ofEquiv (Fin 5) M.labels
  have unit := ribbonTwist_norm_one M.ribbon (M.labels 3)
  obtain ⟨E,⟨mon⟩,add,linear,dual⟩ := dual_marked M (M.conjugate (starRingAut (R := ℂ))) (by
    rw [M.conjugate_twistScalar]
    change _ = (conj (twistScalar ℂ M.ribbon (M.labels 3)))⁻¹
    rw [← Complex.inv_eq_conj unit,inv_inv])
  refine ContravariantTensor.of_dual_conjugation (C := M.C) E ?_ ?_
  · intro X Y z f
    exact linear z f
  intro i
  obtain ⟨i,rfl⟩ := M.labels.surjective i
  exact dual i

end CatLib.AdjointThreeFour
