/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:09:34 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.HopfFusionTables
public import CatLib.TensorCategory.Reconstruction.HopfClassification
public import CatLib.FusionCategory.Finiteness.ModularTables

/-! # Finitely many tensor categories underlying the semisimple Hopf algebras of fixed dimension -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteHopfAlgebra
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteModuleRep.semisimpleFusion
universe w
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {J : Type w} (H : J → FiniteHopfAlgebra k) [∀ j, IsSemisimpleRing (H j).A]
  {d : ℕ} (hd : ∀ j, finrank k (H j).A = d)
local notation "Rep" i => FiniteModuleRep k (FiniteHopfAlgebra.A (H i))

include hd in
/-- Finitely many linear tensor equivalence classes contain all the
representation categories of a family of fixed-dimensional semisimple Hopf algebras. -/
theorem finite_rep_categories :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ E : (Rep i) ≌ (Rep j),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  classical
  let (j : J) : Finite (SimpleClass (Rep j)) := FiniteAbelianCategory.finite_simples (k := k)
  let (j : J) : Fintype (SimpleClass (Rep j)) := Fintype.ofFinite _
  let rank (j : J) : Fin (d+1) := ⟨Fintype.card (SimpleClass (Rep j)),
    Nat.lt_succ_of_le ((FiniteModuleRep.card_simples_le_finrank k (H j).A).trans_eq (hd j))⟩
  apply finite_representatives_of_finite_range rank (Set.toFinite _)
  intro r hr
  let K := {j : J // rank j = r}
  let (j : K) : Fintype (SimpleClass (Rep j.val)) := Fintype.ofFinite _
  let e (j : K) : Fin r.val ≃ SimpleClass (Rep j.val) :=
    (Fintype.equivFinOfCardEq (congrArg Fin.val j.property)).symm
  apply finite_tensor_family_of_finite_tables (C := fun j : K => Rep j.val) k e
  let decode (t : Fin r.val → Fin r.val → Fin r.val → Fin (d^3+1)) : FusionTable r.val :=
    fun i j s => (t i j s).val
  apply (Set.finite_range decode).subset
  rintro _ ⟨j,rfl⟩
  let t (a b c : Fin r.val) : Fin (d^3+1) := ⟨categoryTable k (e j) a b c, by
    apply Nat.lt_succ_of_le
    simpa only [← hd j.val,categoryTable] using
      FiniteModuleRep.fusionMultiplicity_le_cube k (H j.val).A (e j a) (e j b) (e j c)⟩
  exact ⟨t,rfl⟩

end CatLib.FiniteHopfAlgebra
