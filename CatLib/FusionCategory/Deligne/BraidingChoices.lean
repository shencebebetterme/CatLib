/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:53:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidingPullback
public import CatLib.FusionCategory.Deligne.Factors
public import CatLib.FusionCategory.Finiteness.Braidings
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Independent choices of braiding on the two Deligne factors

The two fully faithful unit sections recover the actual braidings on
the factors. This gives a lower bound that is invariant under tensor
equivalence, even when the two factors are equivalent.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u

variable (k : Type u) [Field k] [IsAlgClosed k] (A B : Type (u+1))
    [Category.{u} A] [Category.{u} B] [FusionCategory k A] [FusionCategory k B]

/-- Componentwise braiding on the concrete matrix Deligne product. -/
@[instance_reducible] def pairBraiding (p : BraidedCategory A × BraidedCategory B) :
    BraidedCategory (FusionProduct k A B) :=
  letI := p.1
  letI := p.2
  inferInstance

omit [IsAlgClosed k] in
theorem pairBraiding_injective : Function.Injective (pairBraiding k A B) := by
  let := (leftFullyFaithful k A B).faithful
  let := (leftFullyFaithful k A B).full
  let := (rightFullyFaithful k A B).faithful
  let := (rightFullyFaithful k A B).full
  have first (p : BraidedCategory A × BraidedCategory B) :
      pullBraiding (leftFactor k A B) (pairBraiding k A B p) = p.1 := by
    let := p.1
    let := p.2
    exact pullBraiding_of_braided (leftFactor k A B)
  have second (p : BraidedCategory A × BraidedCategory B) :
      pullBraiding (rightFactor k A B) (pairBraiding k A B p) = p.2 := by
    let := p.1
    let := p.2
    exact pullBraiding_of_braided (rightFactor k A B)
  intro p q e
  exact Prod.ext (by rw [← first p,← first q,e]) (by rw [← second p,← second q,e])

/-- Tensor equivalence transports all the independent choices to the given category. -/
theorem card_braidings_le {C : Type*} [Category* C] [FusionCategory k C]
    (h : TensorCategory.IsTensorEquivalent k C (FusionProduct k A B)) :
    Nat.card (BraidedCategory A) * Nat.card (BraidedCategory B) ≤ Nat.card (BraidedCategory C) := by
  obtain ⟨E,m,_,_⟩ := (TensorCategory.isTensorEquivalent_iff k _ _).mp h
  let := finite_braidings k C
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ ((pullBraiding_injective E.functor).comp
    (pairBraiding_injective k A B))

end CatLib.DeligneTensorProduct
