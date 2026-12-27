/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:46:21 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Tower.Bessel
public import CatLib.OperatorAlgebra.Subfactor.Tower.Centre
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! # The size of the relative commutants

The trace inner product on the ambient level restricts to the relative
commutant. Gram–Schmidt turns its independent families into orthonormal
ones without imposing any completeness assumption on the level.
-/

@[expose] public section
namespace CatLib.Subfactor.IsJonesTower

open Tower

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

private theorem le_index_pow (h : IsAlgebraicJonesTower T e tr)
    (hs : ∀ i, ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt T e i a fun j => star (a j))
    (hc : ∀ x ∈ relativeCommutant (T 0) (T 0), ∃ c : ℂ, x = c • (1 : B))
    (k : ℕ) {n : ℕ}
    (hn : n ≤ Module.rank ℂ (relativeCommutant (T 0) (T k))) :
    (n : ℝ) ≤ ((tr (e 1))⁻¹ ^ k).re := by
  let W := relativeCommutant (T 0) (T k)
  let f := (StarSubalgebra.inclusion (show W ≤ T k from inf_le_right)).toAlgHom.toLinearMap
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : T k => (z : B)) h)
  let core : InnerProductSpace.Core ℂ (T k) :=
    { h.core k with
      definite := fun x hx => Subtype.ext (h.eq_zero_of_tr_star_mul_self x.2 hx) }
  let := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (T k) := InnerProductSpace.ofCore core.toCore
  let := NormedAddCommGroup.induced W (T k) f hf
  let : InnerProductSpace ℂ W := InnerProductSpace.induced f
  obtain ⟨a, ha⟩ := exists_linearIndependent_of_le_rank hn
  let b := InnerProductSpace.gramSchmidtNormed ℂ a
  have hb : Orthonormal ℂ b := InnerProductSpace.gramSchmidtNormed_orthonormal ha
  have hbnd := card_le_index_pow h hs hc (fun i => (b i : B)) (fun i => (b i).2)
    (orthonormal_iff_ite.mp hb)
  simpa using hbnd

/-- A relative commutant of two tower levels is finite-dimensional. Its
dimension is bounded by the index to the power of the distance between levels.
No factoriality assumption beyond the original inclusion is needed. -/
theorem relativeCommutant_bound (hJ : IsJonesTower N M T e tr) (i k : ℕ) :
    Module.Finite ℂ (relativeCommutant (T i) (T (i + k))) ∧
    (Module.finrank ℂ (relativeCommutant (T i) (T (i + k))) : ℝ) ≤
      (VonNeumannAlgebra.jonesIndex N M).toReal ^ k := by
  let S := fun j => T (i + j)
  let f := fun j => if j = 0 then (0 : B) else e (i + j)
  have h : IsAlgebraicJonesTower S f tr := hJ.isAlgebraic.restart i
  have hs (j : ℕ) : ∃ (n : ℕ) (a : Fin n → B), IsBasisPairAt S f j a fun m => star (a m) := by
    obtain ⟨n, a, ha⟩ := exists_isBasisPairAt_star hJ (i + j)
    exact ⟨n, a, ha⟩
  have hc := exists_eq_smul_one_of_mem_relativeCommutant_self hJ i
  have hle {m : ℕ} (hm : m ≤ Module.rank ℂ (relativeCommutant (S 0) (S k))) :=
    le_index_pow h hs hc k hm
  obtain ⟨n, hn⟩ := exists_nat_gt ((tr (f 1))⁻¹ ^ k).re
  have hfin : Module.Finite ℂ (relativeCommutant (S 0) (S k)) := by
    apply Module.rank_lt_aleph0_iff.mp
    exact lt_trans (lt_of_not_ge fun h' => hn.not_ge (hle h'))
      (Cardinal.natCast_lt_aleph0 (n := n))
  refine ⟨hfin, ?_⟩
  obtain ⟨r, hr, hre⟩ := hJ.isAlgebraic.exists_tau_pos
  have hb := hle (Module.finrank_eq_rank _ _).le
  have hf : f 1 = e (i + 1) := rfl
  rw [hf, hJ.isAlgebraic.tr_e i, hre, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hb
  rw [hJ.jonesIndex_eq, hre, Complex.ofReal_re, ENNReal.toReal_ofReal (by positivity)]
  exact hb

/-- All relative commutants over the base are finite-dimensional. -/
theorem finite_relativeCommutant (hJ : IsJonesTower N M T e tr) (k : ℕ) :
    Module.Finite ℂ (relativeCommutant (T 0) (T k)) := by
  have h := (hJ.relativeCommutant_bound 0 k).1
  rwa [Nat.zero_add] at h

end CatLib.Subfactor.IsJonesTower
