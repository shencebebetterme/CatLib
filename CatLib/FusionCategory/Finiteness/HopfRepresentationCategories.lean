/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:09:34 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension
public import CatLib.TensorCategory.Reconstruction.HopfClassification
public import CatLib.FusionCategory.Finiteness.ModularBound

/-! # Finitely many tensor categories underlying the semisimple Hopf algebras of fixed dimension -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteHopfAlgebra
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteModuleRep.semisimpleFusion
universe w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {J : Type w} (H : J → FiniteHopfAlgebra k) [∀ j, IsSemisimpleRing (H j).A]
  {d : ℕ} (hd : ∀ j, finrank k (H j).A = d)
local notation "Rep" i => FiniteModuleRep k (FiniteHopfAlgebra.A (H i))

include hd in
/-- Finitely many linear tensor equivalence classes contain all the
representation categories of a family of fixed-dimensional semisimple Hopf algebras. -/
theorem finite_rep_categories :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ E : (Rep i) ≌ (Rep j),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  apply finite_tensor_family_of_bounded_dimension k (fun j => Rep j) (D := d)
  intro j
  rw [FiniteModuleRep.fusionGlobalFPDim_eq_finrank, hd j]

end CatLib.FiniteHopfAlgebra
