/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Operations

/-! # Lie algebra coinvariants and conformal blocks -/

@[expose] public section

namespace CatLib.ConformalBlocks

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M]
  [Module R M] [LieRingModule L M] [LieModule R L M]

/-- The span of all current actions on `M`. For §7.3 take `L = 𝔤(C − p)` and let `M`
be the tensor product of the modules at the marked points, with the Laurent expansion action. -/
abbrev currentRelations : Submodule R M :=
  (⁅(⊤ : LieIdeal R L), (⊤ : LieSubmodule R L M)⁆ : LieSubmodule R L M).toSubmodule

/-- The coinvariants of an `L`-module `M` over `R` identify every current action with zero. -/
abbrev CurrentCoinvariants := M ⧸ currentRelations R L M

omit [LieModule R L M] in
/-- The class of `⁅x, v⁆` is zero in the coinvariants, for every current `x` and state `v`. -/
theorem currentAction_class_zero (x : L) (v : M) :
    (currentRelations R L M).mkQ ⁅x, v⁆ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top v))

/-- For the module `M` of dual insertions, the dual of its coinvariants is the space of
functionals on `M` annihilating the current relations. No finite-dimensionality is required. -/
def conformalBlockEquivAnnihilator :
    Module.Dual R (CurrentCoinvariants R L M) ≃ₗ[R] (currentRelations R L M).dualAnnihilator :=
  (currentRelations R L M).dualQuotEquivDualAnnihilator

/-- Coefficient reduction by an ideal preserves the Lie action on the module. -/
def coefficientSubmodule (I : Ideal R) : LieSubmodule R L M where
  toSubmodule := I • (⊤ : Submodule R M)
  lie_mem {x m} hm := by
    let D := LieModule.toEnd R L M x
    have h : (I • (⊤ : Submodule R M)).map D ≤ I • ⊤ := by
      rw [Submodule.map_smul'']
      gcongr
      exact le_top
    exact h ⟨m, hm, rfl⟩

/-- Formation of coinvariants commutes with passage to a coefficient fiber.
For a maximal ideal this is the algebraic fiber identity in BK Lemma 7.4.2. -/
noncomputable def coinvariants_modIdeal (I : Ideal R) :
    (CurrentCoinvariants R L M ⧸ I • (⊤ : Submodule R (CurrentCoinvariants R L M))) ≃ₗ[R]
      CurrentCoinvariants R L (M ⧸ coefficientSubmodule R L M I) := by
  let A := currentRelations R L M
  let B := coefficientSubmodule R L M I
  let q := LieSubmodule.Quotient.mk' B
  have hI : B.toSubmodule.map A.mkQ = I • ⊤ := by
    change (I • (⊤ : Submodule R M)).map A.mkQ = _
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  have hA : A.map B.toSubmodule.mkQ = currentRelations R L (M ⧸ B) := by
    have h := LieSubmodule.map_bracket_eq (⊤ : LieSubmodule R L M) q (⊤ : LieIdeal R L)
    rw [LieModuleHom.map_top, LieSubmodule.Quotient.range_mk'] at h
    exact congrArg LieSubmodule.toSubmodule h
  exact (Submodule.quotEquivOfEq _ _ hI.symm).trans
    ((Submodule.quotientQuotientEquivQuotientSup A B.toSubmodule).trans
      ((Submodule.quotEquivOfEq _ _ (sup_comm A B.toSubmodule)).trans
        ((Submodule.quotientQuotientEquivQuotientSup B.toSubmodule A).symm.trans
          (Submodule.quotEquivOfEq _ _ hA))))

/-- On the class of a state, the fiber equivalence retains the same representative. -/
@[simp] theorem coinvariants_modIdeal_mk (I : Ideal R) (m : M) :
    coinvariants_modIdeal R L M I (Submodule.Quotient.mk ((currentRelations R L M).mkQ m)) =
      (currentRelations R L (M ⧸ coefficientSubmodule R L M I)).mkQ
        ((coefficientSubmodule R L M I).toSubmodule.mkQ m) := rfl

end CatLib.ConformalBlocks
