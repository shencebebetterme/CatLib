/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:57 +08:00
-/
module

import CatLib.HopfAlgebra.Quantum.SchurWeyl

noncomputable section
open CatLib CategoryTheory CatLib.HeckeAlgebra CatLib.HeckeAlgebra.Seminormal
open CatLib.QuantumGroup.GL CatLib.QuantumSchurWeyl CatLib.AdjacentRelations

variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1)
local notation "hg" => isGeneric_mul_self q.ne_zero h

example (μ : Shapes (m+1) n) :
    IsSpechtSpecialization q μ.1 (spechtRep q hg μ.1) ∧
      ∀ Y, IsSpechtSpecialization q μ.1 Y → Nonempty (Y ≅ spechtRep q hg μ.1) :=
  (schurWeyl q m n h).2.2.2.1 μ

example (μ : YD n) (w : List (Fin (n-1))) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 (spechtCharacter μ w) =
      (μ.1.spechtSubrep ℚ).toRepresentation.character
        ((finCongr μ.2.symm).permCongr (w.map fun i => transposition n i.val).prod) :=
  (trace_spechtRep isGeneric_one_sq μ w).symm.trans (trace_spechtRep_one μ w)

example (μ : YD n) (w : List (Fin (n-1))) :
    LinearMap.trace k _ ((spechtRep q hg μ).ρ (w.map (T _ _)).prod) =
      LaurentPolynomial.eval₂ (Int.castRingHom k) q (spechtCharacter μ w) :=
  trace_spechtRep hg μ w

example (μ : YoungDiagram) :
    Nonempty (CatLib.Specht.space ℚ (μ.toPartition (n := μ.cells.card) rfl) ≃ₗ[ℚ]
      (μ.spechtSubrep ℚ).toSubmodule) :=
  ⟨μ.exists_projectorEquiv.choose⟩

#print axioms YoungDiagram.exists_projectorEquiv
#print axioms CatLib.HeckeAlgebra.Seminormal.exists_polytabloidEquiv
#print axioms CatLib.HeckeAlgebra.Seminormal.trace_spechtRep
#print axioms CatLib.HeckeAlgebra.nonempty_iso_spechtRep
#print axioms CatLib.QuantumGroup.GL.schurWeyl
