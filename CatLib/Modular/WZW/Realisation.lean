/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:35:14 +08:00
-/
module

public import CatLib.Modular.WZW.FiniteCartan
public import Mathlib.LinearAlgebra.RootSystem.Base
import all Mathlib.LinearAlgebra.Matrix.Cartan.Realisation

/-! # The based root systems of the WZW families

The canonical Cartan realisation uses the two copies of the coordinate
space for roots and coroots. The pairing between them has matrix `A`.
Its simple pairs form a base indexed by the nodes of the input diagram.
-/

@[expose] public section
noncomputable section

namespace CartanMatrix.Realisation

variable {I R M N : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (r : Realisation I R M N)

/-- Inclusion of the original simple pairs in the Weyl orbits. -/
def simplePair : I ↪ r.idx where
  toFun i := ⟨(r.sRoot i, r.sCoroot i), r.sPair_mem_idx i⟩
  inj' := fun _ _ h => r.injective_sRoot (congrArg (fun x : r.idx => x.val.1) h)

theorem simplePair_pairingIn (i j : I) :
    r.toRootPairing.pairingIn ℤ (r.simplePair i) (r.simplePair j) = r.matrix i j := by
  apply (algebraMap ℤ R).injective_int
  rw [RootPairing.algebraMap_pairingIn]
  exact r.pairingMatrix i j

/-- Simple root pairs of the realisation give a base. The integral span
conditions follow from the Weyl orbit construction of the roots. -/
def simpleBase : r.toRootPairing.Base :=
  RootPairing.Base.mkOfPairwiseLEZero r.toRootPairing
    (s := Finset.univ.map r.simplePair)
    (by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ,
        linearIndepOn_range_iff r.simplePair.injective]
      exact r.lin_ind_sRoot)
    (by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
      rw [simplePair_pairingIn]
      exact r.isCartan.offDiag_nonpos i j (fun e => h (congrArg _ e)))
    (by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      exact fun i => (r.idx_subset_span_int_sprod_span_int i.property).2)
    (by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
      exact fun i => (r.idx_subset_span_int_sprod_span_int i.property).1)

theorem simpleBase_support : r.simpleBase.support = Finset.univ.map r.simplePair :=
  RootPairing.Base.mkOfPairwiseLEZero_support ..

/-- Number the canonical base by the original Cartan indices. -/
def simpleEquiv : I ≃ r.simpleBase.support :=
  Equiv.ofBijective
    (fun i => ⟨r.simplePair i, by rw [r.simpleBase_support]; simp⟩)
    ⟨fun _ _ h => r.simplePair.injective (congrArg Subtype.val h), by
      rintro ⟨j, hj⟩
      rw [r.simpleBase_support, Finset.mem_map] at hj
      obtain ⟨i, _, rfl⟩ := hj
      exact ⟨i, rfl⟩⟩

end CartanMatrix.Realisation

namespace CatLib.WZW.DynkinType

private def nodeOrder : (t : DynkinType) → Fin t.rank → ℕ
  | .E₆ | .E₇ | .E₈ => fun i => if i.val = 1 then 4 else i.val
  | _ => Fin.val

private theorem prevNode (t : DynkinType) :
    ∀ i, i.val ≠ 0 → ∃ j, t.nodeOrder j < t.nodeOrder i ∧ t.cartan i j ≠ 0 := by
  cases t with
  | A n h | B n h | C n h =>
    intro i hi
    have ei : i.val < n := i.isLt
    refine ⟨⟨i.val - 1, by omega⟩, by simp only [nodeOrder]; omega, ?_⟩
    simp only [cartan, CartanMatrix.A, CartanMatrix.B, CartanMatrix.C, Matrix.of_apply,
      Fin.ext_iff]
    split_ifs <;> omega
  | D n h =>
    intro i hi
    have ei : i.val < n := i.isLt
    refine ⟨⟨if i.val + 1 = n then n - 3 else i.val - 1, by
      change _ < n
      split <;> omega⟩, ?_, ?_⟩
    · simp only [nodeOrder]; split <;> omega
    · simp only [cartan, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
      grind
  | _ => simp only [rank, nodeOrder, cartan, Fin.exists_fin_succ, Fin.exists_fin_zero]; decide

/-- The listed diagrams are connected, hence their Cartan matrices are
indecomposable. Every node has a descending path to node zero. -/
theorem indecomposable (t : DynkinType) : t.cartan.IsIndecomposable := by
  apply (t.cartan.isIndecomposable_iff_blockTriangular_const (α := ℕ)).mpr
  intro b hb
  let z : Fin t.rank := ⟨0, t.rank_pos⟩
  refine ⟨b z, funext fun i => ?_⟩
  change b i = b z
  induction i using WellFounded.induction (measure t.nodeOrder).wf with
  | h i ih =>
    by_cases e : i.val = 0
    · exact congrArg b (Fin.ext e)
    obtain ⟨j, hj, hn⟩ := t.prevNode i e
    have hn' := (t.finiteCartan.zero_comm i j).not.mp hn
    have eq : b i = b j := le_antisymm
      (le_of_not_gt (fun h => hn (hb h))) (le_of_not_gt (fun h => hn' (hb h)))
    exact eq.trans (ih j hj)

variable (t : DynkinType) (R : Type*) [Field R] [CharZero R]

/-- The simple roots and coroots are the standard bases of two copies of
`Fin t.rank → R` with pairing matrix `t.cartan`. -/
abbrev realisation := t.finiteCartan.toRealisation (t.finiteCartan.isUnit_map R).invertible

/-- The reduced crystallographic root system of this Dynkin type. -/
abbrev rootPairing := (t.realisation R).toRootPairing

instance isRootSystem : (t.rootPairing R).IsRootSystem :=
  inferInstanceAs (t.finiteCartan.toRootPairing R).IsRootSystem

instance irreducible : (t.rootPairing R).IsIrreducible := by
  let : Nonempty (Fin t.rank) := ⟨⟨0, t.rank_pos⟩⟩
  exact t.finiteCartan.isIrreducible_toRootPairing R t.indecomposable

/-- The simple system with the original Cartan matrix. -/
abbrev base : (t.rootPairing R).Base := (t.realisation R).simpleBase

/-- Original node numbering of the base. -/
abbrev simpleIndex : Fin t.rank ≃ (t.base R).support := (t.realisation R).simpleEquiv

@[simp] theorem simple_root (i : Fin t.rank) :
    (t.rootPairing R).root (t.simpleIndex R i) = Pi.single i 1 := by
  exact (t.realisation R).toRootPairing_root (t.simpleIndex R i)

@[simp] theorem simple_coroot (i : Fin t.rank) :
    (t.rootPairing R).coroot (t.simpleIndex R i) = Pi.single i 1 := by
  exact (t.realisation R).toRootPairing_coroot (t.simpleIndex R i)

@[simp] theorem pairing_simple (i j : Fin t.rank) :
    (t.rootPairing R).pairingIn ℤ (t.simpleIndex R i) (t.simpleIndex R j) = t.cartan i j :=
  (t.realisation R).simplePair_pairingIn i j

end CatLib.WZW.DynkinType
