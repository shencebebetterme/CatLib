/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:55:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PadicCoefficients
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality

/-! # A place with values in the completed algebraic closure

For the Galois action at the reduction prime we need the completion of
the algebraic closure. Every point has a convergent sequence in the
algebraic closure, so completion preserves the cardinality here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Cardinal Filter

theorem completed_place (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* ℂ_[p]) := by
  obtain ⟨e⟩ := padic_iso p
  have d : DenseRange (fun x : PadicAlgCl p => (x : ℂ_[p])) :=
    UniformSpace.Completion.denseRange_coe
  choose u mem lim using fun x => mem_closure_iff_seq_limit.mp (d x)
  choose v eq using mem
  have inj : Function.Injective v := by
    intro x y h
    have k : u x = u y := by
      ext n
      rw [← eq x n,h,eq y n]
    exact tendsto_nhds_unique (lim x) (k.symm ▸ lim y)
  have card : #ℂ_[p] ≤ 𝔠 := by
    apply (Cardinal.mk_le_of_injective inj).trans
    rw [← Cardinal.power_def,← Cardinal.mk_congr e.toEquiv,Cardinal.mk_complex,
      Cardinal.mk_nat,Cardinal.continuum_power_aleph0]
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.mp (mk_complex.trans (le_antisymm
      (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p]) card)))

end CatLib.Frobenius.External.Companion
