/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:04:53 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Parameters

/-! # Tensor classes over the adjoint E₈ parameter set

Changing the scalar action gives actual bijections of the fibers. Thus
the classification reduces to a fixed dimension and a fixed trivalent
phase. This also gives the exact factor of eight in the class count.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
universe u v

local notation "L" => Model.adjointE8.table_laws

-- Object and morphism universes vary independently.
set_option linter.checkUnivs false in
abbrev TensorClasses := Quotient (Realization.tensorSetoid.{u,v} ℂ L)

/-- The dimension and central scalar do not depend on the representative. -/
def classParameter : TensorClasses.{u,v} → Parameter :=
  Quotient.lift parameter fun P Q a => parameter_eq_of_equivalence P Q
    ((Realization.tensorSetoid_iff P Q).mp a)

theorem classParameter_surjective : Function.Surjective classParameter.{1,0} := by
  intro p
  obtain ⟨σ,hσ⟩ := p.realized
  exact ⟨Quotient.mk _ (realization.conjugate σ),hσ⟩

set_option linter.checkUnivs false in
abbrev Fiber (p : Parameter) := {x : TensorClasses.{u,v} // classParameter x = p}

def fiberEquiv (p q : Parameter) : Fiber.{u,v} p ≃ Fiber q := by
  let σ := (p.transitive q).choose
  have d : σ p.dimension = q.dimension := (p.transitive q).choose_spec.1
  have s : σ p.scalar = q.scalar := (p.transitive q).choose_spec.2
  refine Equiv.subtypeEquiv (Realization.onTensor σ) fun x => ?_
  obtain ⟨P⟩ := x
  change parameter P = p ↔ parameter (P.conjugate σ) = q
  obtain ⟨d',s'⟩ := parameter_conjugate P σ
  rw [Parameter.ext_iff,Parameter.ext_iff,d',s',← d,← s,σ.injective.eq_iff,σ.injective.eq_iff]

/-- Classifying all tensor equivalence classes reduces exactly to any
one chosen fiber, including a positive-dimensional one. -/
def tensorEquivFiber (p : Parameter) :
    TensorClasses.{u,v} ≃ Parameter × Fiber p :=
  (Equiv.sigmaFiberEquiv classParameter).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun q => fiberEquiv q p)

theorem tensor_count_fiber (p : Parameter) :
    Nat.card TensorClasses.{u,v} = 8 * Nat.card (Fiber.{u,v} p) := by
  rw [Nat.card_congr (tensorEquivFiber p),Nat.card_prod,Parameter.card]

theorem eight_dvd_tensor_count : 8 ∣ Nat.card TensorClasses.{u,v} :=
  ⟨_,tensor_count_fiber (parameter realization)⟩

/-- A set of eight pairwise inequivalent concrete realizations. -/
def representative (p : Parameter) : Realization.{1,0} ℂ L :=
  realization.conjugate p.realized.choose

@[simp] theorem parameter_representative (p : Parameter) :
    parameter (representative p) = p := p.realized.choose_spec

theorem representative_iff (p q : Parameter) :
    TensorCategory.IsTensorEquivalent ℂ (representative p).C (representative q).C ↔ p = q := by
  refine ⟨fun a => ?_,?_⟩
  · simpa only [parameter_representative] using parameter_eq_of_equivalence _ _ a
  · rintro rfl
    exact (Realization.tensorSetoid_iff _ _).mp ((Realization.tensorSetoid ℂ L).refl _)

end CatLib.RankFour.AdjointE8
