/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:10:44 +08:00
-/
module

public import CatLib.LieTheory.LocallyNilpotentGenerators
public import CatLib.LieTheory.HighestWeight.CyclicWeightLine
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.NoncommRing

/-! # Finite-dimensionality of cyclic integrable modules -/

@[expose] public section
namespace CatLib.LieTheory
open Module LieModule LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- A nonzero adjoint weight operator is nilpotent in every finite-dimensional
representation. Otherwise its powers give infinitely many distinct eigenvalues
of the commutator on the endomorphism space. -/
theorem nilpotent_weight_operator [FiniteDimensional K V]
    (h e : L) {a : K} (ha : a ≠ 0) (he : ⁅h,e⁆ = a • e) :
    IsNilpotent (toEnd K L V e) := by
  let X := toEnd K L V e
  let H := toEnd K L V h
  have hx : ⁅H,X⁆ = a • X := by
    unfold H X
    rw [← LieHom.map_lie, he, map_smul]
  have pw (n : ℕ) : ⁅H,X^n⁆ = ((n : K)*a) • X^n := by
    induction n with
    | zero => simp [LieRing.of_associative_ring_bracket]
    | succ n ih =>
      rw [pow_succ, show ⁅H,X^n * X⁆ = ⁅H,X^n⁆ * X + X^n * ⁅H,X⁆ by
        simp only [LieRing.of_associative_ring_bracket]; noncomm_ring, ih, hx,
        smul_mul_assoc, mul_smul_comm, ← add_smul, Nat.cast_succ, add_mul, one_mul]
  by_contra hn
  have inf : (Set.range fun n : ℕ => (n : K) * a).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => Nat.cast_injective (mul_right_cancel₀ ha h))
  apply inf
  apply (ad K (End K V) H).finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (pw n),
    fun heq => hn ⟨n,heq⟩⟩

variable [FiniteDimensional K L] {ι : Type*} {S : ι → LieSubalgebra K L}

/-- Kirillov 8.58 in generating-family form. For simple-root sl₂ subalgebras
take `s` to consist of the raising and lowering operators with weights ±2.
Cyclicity suffices in place of the highest-weight assumption. -/
theorem finiteDimensional_of_integrable {s : Set L}
    (gen : LieSubalgebra.lieSpan K L s = ⊤)
    (roots : ∀ x ∈ s, ∃ i, ∃ h e : S i, (e : L) = x ∧
      ∃ a : K, a ≠ 0 ∧ ⁅h,e⁆ = a • e)
    (integ : IsIntegrableFor S V) (v : V) (cyclic : LieSubmodule.lieSpan K L {v} = ⊤) :
    FiniteDimensional K V := by
  refine finiteDimensional_of_locallyNilpotent_generators gen ?_ _ (Set.finite_singleton v) cyclic
  intro x hx u
  obtain ⟨i,h,e,rfl,a,ha,he⟩ := roots x hx
  let N := LieSubmodule.lieSpan K (S i) {u}
  have : FiniteDimensional K N := integ u i
  let u' : N := ⟨u, LieSubmodule.subset_lieSpan rfl⟩
  obtain ⟨d,hd⟩ := nilpotent_weight_operator (V := N) h e ha he
  refine ⟨d,?_⟩
  have hpow := LieSubmodule.coe_toEnd_pow K (S i) V N e u' d
  rw [hd, LinearMap.zero_apply] at hpow
  exact hpow.symm

end CatLib.LieTheory
