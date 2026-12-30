/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:05:43 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Classes
public import CatLib.Classification.RankFour.IzumiXu.ScalarAction
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # The equivariantization correspondence preserves the Galois action -/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory FusionTable TensorCategory IzumiXu
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
local notation "Laws" => RankFive.table_laws Model.izumiEquivariantization

theorem unique_scalar (P : Realization ℂ Laws) (Q : Realization ℂ Laws) :
    ∃! b, IsTensorEquivalent ℂ (P.conjugate (Galois.automorphism .six b)).C Q.C := by
  obtain ⟨b,p,_⟩ := exists_unique P.table_eq
  obtain ⟨c,q,_⟩ := exists_unique Q.table_eq
  exact Galois.unique_conjugation .six _ conjugate_iff p q

theorem tensorClasses_onTensor (σ : ℂ ≃+* ℂ) (x : Quotient tensorRel.{u,v}) :
    tensorClasses (Realization.onTensor σ x) =
      Galois.translate (Galois.coordinate .six σ) (tensorClasses x) := by
  refine Galois.tensor_permutation .six Reflection.realization tensorClasses conjugate_iff ?_ σ x
  intro P
  exact (Realization.resize_equivalent _).symm.trans
    ((Realization.tensorSetoid_iff _ _).mp (tensor_realization P).choose_spec.1)

/-- Reduction along the central involution is equivariant under every field automorphism. -/
theorem reductionEquiv_onTensor (σ : ℂ ≃+* ℂ) (x : Quotient tensorRel.{u,v}) :
    reductionEquiv (Realization.onTensor σ x) =
      Realization.onTensor σ (reductionEquiv x) := by
  apply (Classification.tensorClasses .six).injective
  rw [Classification.tensorClasses_onTensor,reductionEquiv,Equiv.trans_apply,
    Equiv.apply_symm_apply,Equiv.trans_apply,Equiv.apply_symm_apply,tensorClasses_onTensor]

theorem unique_embedding (x y : Quotient tensorRel.{u,v}) :
    ∃! b, Realization.onTensor (Galois.automorphism .six b) x = y :=
  Galois.unique_move .six tensorClasses (A := Realization.onTensor) tensorClasses_onTensor x y

theorem fixed_class_iff (σ : ℂ ≃+* ℂ) (x : Quotient tensorRel.{u,v}) :
    Realization.onTensor σ x = x ↔
      σ omega = omega ∧ σ (Galois.d .six) = Galois.d .six :=
  Galois.fixes_iff .six tensorClasses (A := Realization.onTensor) tensorClasses_onTensor σ x

theorem scalar_image_card :
    Nat.card (Set.range (Realization.scalarAction.{u,v} ℂ Laws)) = 4 :=
  Galois.image_card .six tensorClasses.{u,v} (A := Realization.onTensor) tensorClasses_onTensor

end CatLib.RankFive.Izumi
