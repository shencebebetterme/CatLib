/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:32:35 +08:00
-/
module

public import CatLib.ModularFunctor.HandleEncircling
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-! # Galois transport of the handle encircling scalars
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C]
local notation "L" => SimpleClass C

variable [BraidedCategory C] (r : RibbonStructure C)

/-- The partial trace is unchanged by scalar transport. Its
simple-channel coefficient is transported by the field automorphism. -/
theorem conjugate_encircling_scalar (σ : k ≃+* k) (i a : L) :
    let c := r.sMatrix k i a / ribbonSimpleDimensionOver k r i
    letI := FusionCategory.conjugate (C := C) σ
    r.sMatrix k i a / ribbonSimpleDimensionOver k r i = σ c := by
  let c := r.sMatrix k i a / ribbonSimpleDimensionOver k r i
  have h : pivotalPartialRight r.toBraidingTwist.toPivotal
      (doubleBraiding i.rep a.rep).hom = σ.symm (σ c) • 𝟙 i.rep := by
    rw [σ.symm_apply_apply]
    exact simple_encircling k r i a
  let := FusionCategory.conjugate (C := C) σ
  exact smul_left_injective k (id_nonzero i.rep) ((simple_encircling k r i a).symm.trans h)

variable [Fintype (SimpleClass C)] {J : Type*} [Zero J]

/-- A basis of the one-handle block with prescribed vacuum and
encircling eigenvalues. -/
def HasHandleBasis (a : L) (d : J → k) : Prop :=
  ∃ b : Module.Basis J k (𝟙_ C ⟶ handleObject (C := C) k), b 0 = handleVacuum (C := C) k ∧
    ∀ j, b j ≫ handleEncircling k r a = d j • b j

/-- Prescribing the transported eigenvalues only requires the original
Hopf matrix, dimensions and a numbering with vacuum first. -/
theorem conjugate_handle_basis (σ : k ≃+* k) (a : L) (e : J ≃ L)
    (hz : e 0 = fusionUnitClass k) (d : J → k)
    (he : ∀ j, σ (r.sMatrix k (e j) a / ribbonSimpleDimensionOver k r (e j)) = d j) :
    letI := FusionCategory.conjugate (C := C) σ
    HasHandleBasis k r a d := by
  have w (j : J) := (conjugate_encircling_scalar k r σ (e j) a).trans (he j)
  let := FusionCategory.conjugate (C := C) σ
  refine ⟨(handleBasis k).reindex e.symm,?_,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_symm,hz]
    exact handleBasis_vacuum k
  intro j
  rw [Module.Basis.reindex_apply,Equiv.symm_symm,handleBasis_encircling,w]

end CatLib.ModularFunctor
