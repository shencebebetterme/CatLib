/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted from quantum-topology cc485809,
Other/Proofs/Lemmas/Algebra/Lie/Serre/{Lift,Roots}, for R922.
-/
module

public import CatLib.LieTheory.Serre
import Mathlib.Algebra.Lie.EngelSubalgebra

/-! # Serre generators and local nilpotence of their adjoint actions

The quotient relations and generation argument work over any commutative
ring and for any integer matrix. The Engel subalgebra incorporates the
Leibniz rule for iterated brackets.
-/

@[expose] public section
noncomputable section
namespace CatLib.Serre
open CartanMatrix LieSubmodule

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] (A : Matrix I I ℤ)

/-- The quotient map sends a free generator to the generator. -/
theorem mkHom_of (x : Generators I) : mkHom k A (FreeLieAlgebra.of k x) = gen k A x := rfl

variable {k A}

/-- The relations vanish in the quotient. -/
theorem mkHom_eq_zero {x : FreeLieAlgebra k (Generators I)} (h : x ∈ Relations.toSet k A) :
    mkHom k A x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (subset_lieSpan h)


/-- The generators satisfy Serre's relations. -/
theorem isSerreFamily_gen :
    IsSerreFamily A (Matrix.ToLieAlgebra k A) (genH k A) (genE k A) (genF k A) where
  lie_H_H i j := by
    have h := mkHom_eq_zero (A := A) (x := Relations.HH k (i, j))
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))))
    simpa [Relations.HH, mkHom_of] using h
  lie_E_F_self i := by
    have h := mkHom_eq_zero (A := A) (x := Relations.EF k (i, i))
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))
    simpa [Relations.EF, mkHom_of, sub_eq_zero] using h
  lie_E_F_ne i j hij := by
    have h := mkHom_eq_zero (A := A) (x := Relations.EF k (i, j))
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))))
    simpa [Relations.EF, mkHom_of, hij] using h
  lie_H_E i j := by
    have h := mkHom_eq_zero (A := A) (x := Relations.HE k A (i, j))
      (Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))))
    simpa [Relations.HE, mkHom_of, sub_eq_zero, map_zsmul] using h
  lie_H_F i j := by
    have h := mkHom_eq_zero (A := A) (x := Relations.HF k A (i, j))
      (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))
    simpa [Relations.HF, mkHom_of, add_eq_zero_iff_eq_neg, map_zsmul] using h
  serre_E i j := by
    have h := mkHom_eq_zero (A := A) (x := Relations.adE k A (i, j)) (Or.inl (Or.inr ⟨_, rfl⟩))
    simp only [Relations.adE, Function.uncurry_apply_pair, Function.comp_apply,
      Module.End.pow_apply] at h
    rw [show ⇑(LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (.E i))) =
      fun z => ⁅FreeLieAlgebra.of k (Generators.E i), z⁆ from rfl, map_iterate_lie,
      LieHom.map_lie] at h
    exact h
  serre_F i j := by
    have h := mkHom_eq_zero (A := A) (x := Relations.adF k A (i, j)) (Or.inr ⟨_, rfl⟩)
    simp only [Relations.adF, Function.uncurry_apply_pair, Function.comp_apply,
      Module.End.pow_apply] at h
    rw [show ⇑(LieAlgebra.ad k (FreeLieAlgebra k (Generators I)) (FreeLieAlgebra.of k (.F i))) =
      fun z => ⁅FreeLieAlgebra.of k (Generators.F i), z⁆ from rfl, map_iterate_lie,
      LieHom.map_lie] at h
    exact h


variable (A) in
/-- A Lie subalgebra that contains every `e_i` and `f_i` is everything. -/
theorem eq_top_of_genE_genF_mem (S : LieSubalgebra k (Matrix.ToLieAlgebra k A))
    (he : ∀ i, genE k A i ∈ S) (hf : ∀ i, genF k A i ∈ S) (y : Matrix.ToLieAlgebra k A) :
    y ∈ S := by
  have hgen : ∀ x, gen k A x ∈ S := fun
    | .H i => show genH k A i ∈ S from
        (isSerreFamily_gen (k := k) (A := A)).lie_E_F_self i ▸ S.lie_mem (he i) (hf i)
    | .E i => he i
    | .F i => hf i
  obtain ⟨a, rfl⟩ := mkHom_surjective k A y
  let ψ := FreeLieAlgebra.lift k fun x => (⟨gen k A x, hgen x⟩ : S)
  have : S.incl.comp ψ = mkHom k A := FreeLieAlgebra.hom_ext fun x => by simp [ψ, mkHom_of]
  rw [← this]
  exact (ψ a).2


/-- The two root-generator families generate the whole Lie algebra. -/
theorem lieSpan_genE_genF :
    LieSubalgebra.lieSpan k (Matrix.ToLieAlgebra k A)
      (Set.range (genE k A) ∪ Set.range (genF k A)) = ⊤ := by
  apply top_unique
  intro x _
  exact eq_top_of_genE_genF_mem A _ (fun i => LieSubalgebra.subset_lieSpan (.inl ⟨i,rfl⟩))
    (fun i => LieSubalgebra.subset_lieSpan (.inr ⟨i,rfl⟩)) x

open LieAlgebra LieSubalgebra

/-- Each positive root generator acts locally nilpotently by brackets. -/
theorem exists_ad_genE_pow_eq_zero (i : I) (x : Matrix.ToLieAlgebra k A) :
    ∃ n : ℕ, (ad k _ (genE k A i) ^ n) x = 0 := by
  have h := isSerreFamily_gen (k := k) (A := A)
  apply (mem_engel_iff k _ _).mp
  apply eq_top_of_genE_genF_mem A
  · intro j
    refine (mem_engel_iff k _ _).mpr ⟨(-A i j).toNat + 1,?_⟩
    rw [Module.End.pow_apply,Function.iterate_succ_apply]
    exact h.serre_E i j
  · intro j
    apply (mem_engel_iff k _ _).mpr
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨3,?_⟩
      change ⁅genE k A i, ⁅genE k A i, ⁅genE k A i, genF k A i⁆⁆⁆ = 0
      rw [h.lie_E_F_self,← lie_skew (genE k A i) (genH k A i),h.lie_H_E,lie_neg,lie_zsmul,
        lie_self,smul_zero,neg_zero]
    · exact ⟨1,by rw [pow_one,ad_apply,h.lie_E_F_ne i j hij]⟩

/-- Each negative root generator acts locally nilpotently by brackets. -/
theorem exists_ad_genF_pow_eq_zero (i : I) (x : Matrix.ToLieAlgebra k A) :
    ∃ n : ℕ, (ad k _ (genF k A i) ^ n) x = 0 := by
  have h := isSerreFamily_gen (k := k) (A := A)
  apply (mem_engel_iff k _ _).mp
  apply eq_top_of_genE_genF_mem A
  · intro j
    apply (mem_engel_iff k _ _).mpr
    rcases eq_or_ne i j with rfl | hij
    · refine ⟨3,?_⟩
      change ⁅genF k A i, ⁅genF k A i, ⁅genF k A i, genE k A i⁆⁆⁆ = 0
      rw [← lie_skew (genF k A i) (genE k A i),h.lie_E_F_self,lie_neg,← lie_skew (genF k A i) (genH k A i),
        h.lie_H_F,neg_neg,lie_neg,lie_zsmul,lie_self,smul_zero,neg_zero]
    · exact ⟨1,by rw [pow_one,ad_apply,← lie_skew (genF k A i) (genE k A j),h.lie_E_F_ne j i hij.symm,neg_zero]⟩
  · intro j
    refine (mem_engel_iff k _ _).mpr ⟨(-A i j).toNat + 1,?_⟩
    rw [Module.End.pow_apply,Function.iterate_succ_apply]
    exact h.serre_F i j

end CatLib.Serre
