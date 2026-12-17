/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:11 +08:00
-/
module

public import CatLib.FusionRing.IrreducibleMatrix
import CatLib.FusionRing.SemilinearLifts
import CatLib.FusionRing.ProjectiveCocycle
import CatLib.FusionRing.LinearizeLifts
import CatLib.FusionRing.FixedMatrix
import CatLib.NumberTheory.CyclotomicSplitting.FactorSet

/-! # Cyclotomic realization over the algebraic closure of ℚ

The trace field controls conjugacy under Galois automorphisms.
A compensating scalar cochain over a larger cyclotomic field makes
the conjugating operators into a semilinear action. Its invariant
vectors span the representation and provide the change of basis.

The public statement uses the ordinary Mathlib algebraic closure.
The auxiliary absolute Galois group and its continuous cohomology
are needed only in the proof.
-/

-- Restore the standard decidable equality on Fin for the public matrix
-- model. The class field library prioritizes classical decidability.
attribute [local instance 1200] instDecidableEqFin

noncomputable section
namespace CatLib.CyclotomicSplitting

open ActionSpan IntermediateField

variable {A : Type*} [Ring A]

/-- A finite integral basis makes the semilinear lifts locally constant.
The factor set becomes a coboundary over a finite cyclotomic extension,
where the fixed vectors give the desired change of basis. -/
private theorem matrix_model {J : Type*} [Finite J] (basis : Module.Basis J ℤ A)
    (n : ℕ) (hn : 0 < n) (M : A →+* Matrix (Fin n) (Fin n) Ω)
    (irr : ∀ U : Submodule Ω (Fin n → Ω),
      (∀ a, ∀ v ∈ U, matrixAction M a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (m : ℕ) (z : Ω) (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (trace : ∀ a, (M a).trace ∈ ℚ⟮z⟯) :
    ∃ d : ℕ, ∃ u : Ω, 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ P : A →+* Matrix (Fin n) (Fin n) Ω,
        (∀ a, (P a).trace = (M a).trace) ∧ (∀ a i j, P a i j ∈ ℚ⟮u⟯) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let Γ := cycloGalGroup m
  have fixed (g : Γ) a : g • (M a).trace = (M a).trace := by
    have hx : (M a).trace ∈ cycloField m := (cycloField_eq hz).symm ▸ trace a
    exact hx g
  obtain ⟨T, hs, hi, lc⟩ := semilinear_lifts M (G := Γ) isLocallyConstant_smul irr fixed basis
  obtain ⟨c, hc, hmul, eq⟩ := projective_cocycle (matrixAction M) irr T hs hi lc
  obtain ⟨l, hl, b, hb, de⟩ := trivialize c hc hmul
  let H := (cycCharMod (Γ := Γ) Ω l).ker
  obtain ⟨τ, sm, it, ct⟩ := linearize_lifts (matrixAction M) (fun g : H => T g.1)
    (fun g => hs g.1) (fun g => hi g.1)
    (fun v => (lc v).comp_continuous continuous_subtype_val) b hb
    (fun g h v => (eq g.1 h.1 v).trans (by rw [de g h]; rfl))
  obtain ⟨P, tr, inv⟩ := fixed_matrix M τ sm it (span_fixed τ sm ct)
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (m*l)
  refine ⟨m*l, u, Nat.mul_pos hm (Nat.pos_of_ne_zero hl.out), hu, P, tr, fun a i j => ?_⟩
  rw [← cycloField_eq hu]
  intro g
  let s : Γ := ⟨g.1, cycCharMod_eq_one_of_dvd (dvd_mul_right m l) g.2⟩
  have h : s ∈ H := by
    have he := cycCharMod_eq_one_of_dvd (dvd_mul_left l m)
      (show cycCharMod Ω (m*l) g.1 = 1 from g.2)
    exact cycCharMod_eq_one_iff.mpr (fun y hy => cycCharMod_eq_one_iff.mp he y hy)
  exact inv a i j ⟨s,h⟩

end CatLib.CyclotomicSplitting
end

namespace CatLib.CyclotomicSplitting
open ActionSpan IntermediateField
variable {A : Type*} [Ring A]

/-- An irreducible algebraic matrix representation of a ring with a
finite integral basis and cyclotomic character has a cyclotomic
matrix model of the same dimension with the same character. -/
public theorem algebraic_matrix_model {J : Type*} [Finite J] (basis : Module.Basis J ℤ A)
    (n : ℕ) (hn : 0 < n) (M : A →+* Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    (irr : ∀ U : Submodule (AlgebraicClosure ℚ) (Fin n → (AlgebraicClosure ℚ)),
      (∀ a, ∀ v ∈ U, matrixAction M a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (m : ℕ) (z : (AlgebraicClosure ℚ)) (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (trace : ∀ a, (M a).trace ∈ ℚ⟮z⟯) :
    ∃ d : ℕ, ∃ u : (AlgebraicClosure ℚ), 0 < d ∧ IsPrimitiveRoot u d ∧
      ∃ P : A →+* Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ a, (P a).trace = (M a).trace) ∧ (∀ a i j, P a i j ∈ ℚ⟮u⟯) :=
  matrix_model basis n hn M irr m z hm hz trace

end CatLib.CyclotomicSplitting
