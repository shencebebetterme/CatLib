module

public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.LinearAlgebra.Dual.Lemmas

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

end CatLib.ConformalBlocks
