/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:52:13 +08:00
-/
module

public import CatLib.NumberTheory.IntegralRootAverage
public import CatLib.RepresentationTheory.ClassOperators
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Algebra.BigOperators.Fin

/-! # The scalar case of Burnside's character lemma

On a finite-order operator the normalized trace is the average of its
eigenvalues, counted with multiplicity. If this average is a nonzero
algebraic integer, all eigenvalues coincide and the operator is scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupCharacter
open Module Polynomial
open scoped BigOperators Classical

/-- A finite-order complex operator with nonzero integral normalized trace acts as a scalar. -/
theorem scalar_of_integral_normalized_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (T : Module.End ℂ V) {n : ℕ}
    (hn : 0 < n) (power : T ^ n = 1) {a : ℂ} (nonzero : a ≠ 0)
    (alg : IsIntegral ℤ a) (trace : LinearMap.trace ℂ V T = Module.finrank ℂ V * a) :
    T = a • 1 := by
  classical
  let roots := T.charpoly.roots.toList
  let z (i : Fin roots.length) := roots[i.val]
  have size : roots.length = Module.finrank ℂ V := by
    rw [show roots.length = T.charpoly.roots.card by simp [roots]]
    rw [(IsAlgClosed.splits T.charpoly).natDegree_eq_card_roots.symm, LinearMap.charpoly_natDegree]
  have mem (i : Fin roots.length) : z i ∈ T.charpoly.roots := by
    exact Multiset.mem_toList.mp (List.getElem_mem (l := roots) i.isLt)
  have tors (i) : IsOfFinOrder (z i) := by
    obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mpr
      (Polynomial.isRoot_of_mem_roots (mem i))).exists_hasEigenvector
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, smul_left_injective (R := ℂ) hv.2 ?_⟩
    simp [← hv.pow_apply, power]
  have sum : ∑ i, z i = Module.finrank ℂ V * a := by
    rw [← trace, Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    simp [z, roots]
  have each (i : Fin roots.length) : z i = a := by
    apply eq_of_integral_root_average (fun _ => 1) z tors a nonzero alg
    · simpa [size] using (Module.finrank_pos (R := ℂ) (M := V))
    · simpa [size] using sum
    · decide
  have mono : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (n := n) (Nat.cast_ne_zero.mpr hn.ne') one_ne_zero).squarefree
    (by simp [power])
  have top : T.eigenspace a = ⊤ := by
    apply top_unique
    rw [← mono.iSup_eigenspace_eq_top]
    apply iSup_le
    intro b
    by_cases h : T.HasEigenvalue b
    · have root := (Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mp h)
      have hr : b ∈ roots := by simpa [roots] using root
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hr
      rw [← eq, show roots[i] = a from each ⟨i,hi⟩]
    · rw [Module.End.hasEigenvalue_iff, not_ne_iff] at h
      simp [h]
  ext v
  exact Module.End.mem_eigenspace_iff.mp ((top : T.eigenspace a = ⊤) ▸ Submodule.mem_top : v ∈ T.eigenspace a)

/-- Burnside's character lemma. If degree and class size are coprime, an irreducible
character vanishes at the class or its representative acts as a scalar. -/
theorem character_eq_zero_or_scalar {G V : Type*} [Group G] [Fintype G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (g : G) (cop : (Module.finrank ℂ V).Coprime (classMembers (ConjClasses.mk g)).card) :
    ρ.character g = 0 ∨ ∃ a : ℂ, ρ g = a • 1 := by
  classical
  let d := Module.finrank ℂ V
  let m := (classMembers (ConjClasses.mk g)).card
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have dpos : 0 < d := Module.finrank_pos
  by_cases zero : ρ.character g = 0
  · exact Or.inl zero
  right
  let a := ρ.character g / d
  have den : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr dpos.ne'
  have da : (d : ℂ) * a = ρ.character g := by rw [mul_comm,div_mul_cancel₀ _ den]
  have ma : IsIntegral ℤ ((m : ℂ) * a) := by
    simpa [m,a,d,ρ.char_one,mul_div_assoc] using class_scalar_isIntegral ρ g
  obtain ⟨u,v,bez⟩ := (Nat.isCoprime_iff_coprime.mpr cop : IsCoprime (d : ℤ) (m : ℤ))
  have coeff : (u : ℂ) * d + (v : ℂ) * m = 1 := by exact_mod_cast bez
  have alg : IsIntegral ℤ a := by
    rw [← one_mul a, ← coeff, add_mul, mul_assoc, mul_assoc, da]
    exact ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := u)).mul (ρ.isIntegral_character g)).add
      ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := v)).mul ma)
  exact ⟨a,scalar_of_integral_normalized_trace (ρ g) (orderOf_pos g)
    (by rw [← map_pow,pow_orderOf_eq_one,map_one]) (div_ne_zero zero den) alg da.symm⟩

end CatLib.FiniteGroupCharacter

