/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:06:36 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.SemisimpleBlocks
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # Bounded fusion tables for finite-dimensional semisimple Hopf algebras

The Wedderburn dimension formula bounds both the number of simple
representations and each of their vector-space dimensions. Faithfulness of
the forgetful functor then bounds every tensor product multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
local notation "I" => SimpleClass (FiniteModuleRep k H)
attribute [local instance] semisimpleFusion
local instance : Finite I := FiniteAbelianCategory.finite_simples (k := k)
local instance : Fintype I := Fintype.ofFinite I

/-- Wedderburn's dimension formula for the simple representations, over the base field. -/
theorem finrank_eq_sum_simple_sq :
    finrank k H = ∑ i : I, (finrank k i.rep.V)^2 := by
  rw [(simpleBlocks k H).finrank_eq,Module.finrank_pi_fintype]
  simp [Module.finrank_linearMap,pow_two]

omit [IsAlgClosed k] [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- Every simple representation has positive vector-space dimension. -/
theorem simple_finrank_pos (i : I) : 0 < finrank k i.rep.V := by
  apply Nat.pos_of_ne_zero
  intro hz
  have : Subsingleton i.rep.V := (Module.finrank_zero_iff.mp hz)
  have e : 𝟙 i.rep = (0 : i.rep ⟶ i.rep) := by
    apply hom_ext
    ext x
    exact Subsingleton.elim _ _
  exact (id_nonzero i.rep) e

/-- Both the rank of the category and the dimension of each irreducible
representation are bounded by the dimension of the Hopf algebra. -/
theorem card_simples_le_finrank : Fintype.card I ≤ finrank k H := by
  rw [finrank_eq_sum_simple_sq]
  calc Fintype.card I = ∑ _i : I, 1 := by simp
       _ ≤ _ := Finset.sum_le_sum fun i _ => by have := simple_finrank_pos k H i; nlinarith

theorem simple_finrank_le (i : I) : finrank k i.rep.V ≤ finrank k H := by
  rw [finrank_eq_sum_simple_sq]
  have h := Finset.single_le_sum (s := (Finset.univ : Finset I))
    (f := fun j : I => (finrank k j.rep.V)^2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans (by nlinarith only [Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (simple_finrank_pos k H i)),sq_nonneg ((finrank k i.rep.V : ℤ)-1)]) h

/-- Bound the multiplicity using the ambient space of linear maps of the
underlying representations. This crude cubic bound suffices for finiteness. -/
theorem fusionMultiplicity_le_cube (i j t : I) :
    fusionMultiplicity k i.rep j.rep t.rep ≤ (finrank k H)^3 := by
  let F := forget k H
  let e : (F.obj t.rep ⟶ F.obj (i.rep ⊗ j.rep)) ≃ₗ[k] (t.rep.V →ₗ[k] (i.rep ⊗ j.rep).V) := ModuleCat.homLinearEquiv
  let : Module.Finite k (F.obj t.rep ⟶ F.obj (i.rep ⊗ j.rep)) := Module.Finite.equiv e.symm
  have inj := LinearMap.finrank_le_finrank_of_injective
    (f := F.mapLinearMap k (X := t.rep) (Y := i.rep ⊗ j.rep)) F.map_injective
  change finrank k (t.rep ⟶ i.rep ⊗ j.rep) ≤ _
  apply inj.trans
  rw [e.finrank_eq, Module.finrank_linearMap]
  change finrank k t.rep.V * finrank k (i.rep.V ⊗[k] j.rep.V) ≤ _
  rw [Module.finrank_tensorProduct,pow_succ,pow_two]
  simpa only [mul_assoc] using Nat.mul_le_mul (simple_finrank_le k H t)
    (Nat.mul_le_mul (simple_finrank_le k H i) (simple_finrank_le k H j))

end CatLib.FiniteModuleRep
