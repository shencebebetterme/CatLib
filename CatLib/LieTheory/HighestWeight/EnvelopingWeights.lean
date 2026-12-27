/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lie/FormalCharacter, Lie/HighestWeightCharacter/WeightSpace.
-/
module

public import CatLib.LieTheory.HighestWeight.OrdinaryWeightQuotients
public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import CatLib.LieTheory.HighestWeight.VermaRadical
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

/-
Formal characters of modules of a semisimple Lie algebra.
-/

/-!
# Formal characters

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and a system of positive roots.
The formal character of a finite-dimensional module is the element `∑ ν, dim M[ν] e^ν` of the
group ring of the linear forms on `h`; it lies in the group ring of the weight lattice.

## Main definitions

* `LieAlgebra.IsKilling.formalCharacter H M`: the formal character of a module `M` of `U(g)`.
* `LieAlgebra.IsKilling.IsDominantWeight H b μ`: `μ` is a dominant integral weight.
* `LieAlgebra.IsKilling.highestWeightCharacter H b μ`: the formal character of the irreducible
  module `V_μ` of highest weight `μ`.
-/

noncomputable section

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

attribute [local instance 100] LieRing.ofAssociativeRing
section Character

variable (M : Type*) [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

variable (K L) in
/-- The Lie action on a module of the universal enveloping algebra. -/
abbrev envelopingAction : L →ₗ⁅K⁆ Module.End K M :=
  ((Algebra.lsmul K K M : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K M).toLieHom).comp (ι K)

/-- A weight space for the restricted action of the Cartan subalgebra. -/
def formalCharacter.weightSpace (ν : Dual K H) : Submodule K M :=
  letI := LieRingModule.compLieHom M (envelopingAction K L M)
  haveI := LieModule.compLieHom (R := K) M (envelopingAction K L M)
  (LieModule.weightSpace M (ν : H → K)).toSubmodule

/-- The ordinary formal character for linear forms on the Cartan subalgebra. -/
def formalCharacter [FiniteDimensional K M] : AddMonoidAlgebra ℤ (Dual K H) :=
  letI := LieRingModule.compLieHom M (envelopingAction K L M)
  haveI := LieModule.compLieHom (R := K) M (envelopingAction K L M)
  CatLib.LieTheory.formalCharacter M
    (⟨⟨fun ν : Dual K H => (ν : H → K), rfl⟩, fun _ _ => rfl⟩ : Dual K H →+ (H → K))
    DFunLike.coe_injective

end Character

variable (b : (rootSystem H).Base)

/-- A dominant integral weight: a linear form `μ` on the Cartan subalgebra whose value at the
coroot of every root positive for the base `b` is a natural number.

See more: standard textbooks
Convention: dominance is asked at every positive coroot, which is the same as at the simple ones, each positive coroot being a combination of simple coroots with natural coefficients. -/
def IsDominantWeight (μ : Dual K H) : Prop :=
  ∀ α : H.root, b.IsPos α → ∃ n : ℕ, μ (coroot α.1) = n

end LieAlgebra.IsKilling
end

/-
Weight spaces of modules of the enveloping algebra of a semisimple Lie algebra.
-/

/-!
# Weight spaces for a Cartan subalgebra

Let `g` be a semisimple Lie algebra with a Cartan subalgebra `h` and `M` a module of `U(g)`.
The weight spaces of `M` in the sense of `formalCharacter.weightSpace` are independent, and a
root vector moves the weight by the root.

## Main statements

* `formalCharacter.iSupIndep_weightSpace`: the weight spaces are independent.
* `formalCharacter.mem_of_weightSpace_ne_bot`: if the weight spaces of a set of forms span `M`,
  every weight of `M` is in the set.
* `formalCharacter.pow_ι_smul_mem_weightSpace`: root vectors shift the weights.
* `formalCharacter_eq_of_linearEquiv`: isomorphic modules have the same formal character.
* `coeff_formalCharacter`: the coefficient of `e^ν` is the dimension of the weight space.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {M : Type*} [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M]

namespace formalCharacter

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- A vector has the weight `ν` when every `h` in the Cartan subalgebra multiplies it by
`ν h`. -/
theorem mem_weightSpace_iff {ν : Dual K H} {v : M} :
    v ∈ weightSpace H M ν ↔ ∀ h : H, ι K (h : L) • v = ν h • v := by
  let _ := LieRingModule.compLieHom M (envelopingAction K L M)
  have _ := LieModule.compLieHom (R := K) M (envelopingAction K L M)
  exact LieModule.mem_weightSpace (M := M) (ν : H → K) v

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Module K M]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] in
/-- The commutation of two elements of `g` acting on a vector. -/
theorem ι_smul_ι_smul (x y : L) (v : M) :
    ι K x • ι K y • v = ι K y • ι K x • v + ι K ⁅x, y⁆ • v := by
  rw [← mul_smul, ← mul_smul, ← add_smul, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  congr 1
  abel

/-- A root vector moves a weight by the root. -/
theorem ι_smul_mem_weightSpace {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    {ν : Dual K H} {v : M} (hv : v ∈ weightSpace H M ν) :
    ι K x • v ∈ weightSpace H M (ν + (rootSystem H).root α) := by
  rw [mem_weightSpace_iff] at hv ⊢
  intro h
  rw [ι_smul_ι_smul, hv h, smul_comm, LinearMap.add_apply, rootSystem_root_apply,
    Weight.toLinear_apply, add_smul]
  congr 1
  rw [show ⁅(h : L), x⁆ = α.1 h • x from lie_eq_smul_of_mem_rootSpace hx h, map_smul, smul_assoc]

/-- The `n`-th power of a root vector moves a weight by `n` times the root. -/
theorem pow_ι_smul_mem_weightSpace {α : H.root} {x : L} (hx : x ∈ rootSpace H (α.1 : H → K))
    {ν : Dual K H} {v : M} (hv : v ∈ weightSpace H M ν) (n : ℕ) :
    (ι K x) ^ n • v ∈ weightSpace H M (ν + n • (rootSystem H).root α) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc]
    exact ι_smul_mem_weightSpace hx ih

variable (H M) in
omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace H M) := by
  let _ := LieRingModule.compLieHom M (envelopingAction K L M)
  have _ := LieModule.compLieHom (R := K) M (envelopingAction K L M)
  exact (CatLib.LieTheory.ordinaryWeightSpaces_independent (K := K) (H := H) (V := M)).comp
    (f := fun ν : Dual K H => (ν : H → K)) DFunLike.coe_injective

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
/-- If the weight spaces of a set of linear forms span the module, every weight of the module
lies in the set. -/
theorem mem_of_weightSpace_ne_bot {S : Set (Dual K H)}
    (hS : (⨆ ν ∈ S, weightSpace H M ν) = ⊤) {ν : Dual K H} (hν : weightSpace H M ν ≠ ⊥) :
    ν ∈ S := by
  by_contra h
  refine hν (disjoint_self.1 (((iSupIndep_weightSpace H M) ν).mono_right ?_))
  refine le_trans (le_top.trans hS.ge) ?_
  exact iSup₂_le fun ν' hν' => le_iSup₂_of_le ν' (fun e => h (e ▸ hν')) le_rfl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- An isomorphism of modules maps weight spaces onto weight spaces. -/
theorem finrank_weightSpace_congr {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (UniversalEnvelopingAlgebra K L) M']
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M']
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] M') (ν : Dual K H) :
    finrank K (weightSpace H M ν) = finrank K (weightSpace H M' ν) := by
  refine LinearEquiv.finrank_eq ((e.restrictScalars K).ofSubmodules _ _ (Submodule.ext fun v => ?_))
  refine ⟨?_, fun hv => ⟨e.symm v, ?_, e.apply_symm_apply v⟩⟩
  · rintro ⟨w, hw, rfl⟩
    refine mem_weightSpace_iff.2 fun h => ?_
    change _ • e w = _ • e w
    rw [← map_smul, mem_weightSpace_iff.1 hw h]
    exact (e.restrictScalars K).map_smul _ w
  · refine mem_weightSpace_iff.2 fun h => e.injective ?_
    rw [map_smul, LinearEquiv.apply_symm_apply, mem_weightSpace_iff.1 hv h]
    refine (((e.restrictScalars K).map_smul _ (e.symm v)).trans ?_).symm
    exact congrArg (_ • ·) (e.apply_symm_apply v)

end formalCharacter

open formalCharacter

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
/-- Only finitely many weights occur in finite dimension. -/
theorem finite_setOf_weightSpace_ne_bot [FiniteDimensional K M] :
    {ν : Dual K H | weightSpace H M ν ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace H M)

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
/-- Reading the simultaneous eigenspace dimension from the character. -/
theorem coeff_formalCharacter [FiniteDimensional K M] (ν : Dual K H) :
    (formalCharacter H M).coeff ν = finrank K (weightSpace H M ν) := rfl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
/-- Isomorphic modules have the same character. -/
theorem formalCharacter_eq_of_linearEquiv {M' : Type*} [AddCommGroup M'] [Module K M']
    [Module (UniversalEnvelopingAlgebra K L) M']
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M'] [FiniteDimensional K M] [FiniteDimensional K M']
    (e : M ≃ₗ[UniversalEnvelopingAlgebra K L] M') :
    formalCharacter H M = formalCharacter H M' := by
  ext ν
  rw [coeff_formalCharacter, coeff_formalCharacter, finrank_weightSpace_congr e ν]

end LieAlgebra.IsKilling
end
