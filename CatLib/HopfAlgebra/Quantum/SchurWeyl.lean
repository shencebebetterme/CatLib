/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SchurWeyl.HighestWeight
public import CatLib.BraidGroup.Hecke.SpechtSpecialization

/-! # Jimbo's quantum Schur–Weyl decomposition

The standard quantum general linear representation has a tensor power
decomposition indexed by Young diagrams with at most as many rows as
the dimension of the representation. Both factors use the same label:
the row lengths give the highest weight on the quantum group side, and
the polytabloid character at one labels the Hecke module.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.GL
open Braid BraidGroup CategoryTheory HeckeAlgebra HeckeAlgebra.Seminormal QuantumSchurWeyl
open scoped TensorProduct DirectSum
attribute [local instance] invertibleOne
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type*} [Field k] (q : kˣ) (m n : ℕ) (h : ∀ d : ℕ, 0 < d → (q:k)^d ≠ 1)
local notation "N" => (m+1)
local notation "a" => ((q:k) - ((q⁻¹:kˣ):k))
local notation "ok" => admissible q.ne_zero h
local notation "hg" => isGeneric_mul_self q.ne_zero h
local notation "L" => schurModule (m := m) (n := n) q ok hg
local notation "S" => spechtRep (n := n) q hg
local notation "P" => schurSpecht (m := m) (n := n) q ok hg

/-- The factors, labels, uniqueness and joint decomposition at any parameter
of infinite multiplicative order, including the zeroth tensor power. -/
theorem schurWeyl :
    (∀ i, jimboHecke q N n (braid a 1 n (σ i)) = jimboOperator q N n i) ∧
    (∀ x y, Commute (Hopf.tensorPowerRep (vectorRep q m ok) n x) (jimboHecke q N n y)) ∧
    (∀ μ : Shapes N n,
      IsHighestWeight q ok (fun j => (μ.1.1.rowLen j : ℤ)) (L μ) ∧
      ∀ X, IsHighestWeight q ok (fun j => (μ.1.1.rowLen j : ℤ)) X → Nonempty (X ≅ L μ)) ∧
    (∀ μ : Shapes N n, IsSpechtSpecialization q μ.1 (S μ.1) ∧
      ∀ Y, IsSpechtSpecialization q μ.1 Y → Nonempty (Y ≅ S μ.1)) ∧
    (∀ μ : Shapes N n, μ.1.1.colLen 0 = 1 →
      Module.finrank k (S μ.1).V = 1 ∧
      ∀ i, (S μ.1).ρ (braid a 1 n (σ i)) = (q:k) • 1) ∧
    (Pairwise fun μ ν : Shapes N n => IsEmpty (L μ ≅ L ν) ∧ IsEmpty (S μ.1 ≅ S ν.1)) ∧
    (∀ μ, Hopf.IsIrreducibleRep (P μ).ρ) ∧
    (Pairwise fun μ ν => IsEmpty (P μ ≅ P ν)) ∧
    ∃ e : (⨂[k]^n (Fin N → k)) ≃ₗ[k] ⨁ μ : Shapes N n, (P μ).V,
      ∀ x v μ, e (jointAction q m n ok x v) μ = (P μ).ρ x (e v μ) := by
  have hP := schurSpecht_simple_pairwise (m := m) (n := n) q ok hg h
  refine ⟨jimboHecke_generator q N n, hecke_gl_commute q m n ok,
    fun μ => ⟨schurModule_highest q ok hg h μ, schurModule_unique q ok hg h μ⟩,
    fun μ => ⟨isSpechtSpecialization_spechtRep q hg μ.1, fun _ => nonempty_iso_spechtRep q hg⟩,
    fun μ hμ => ⟨finrank_spechtRep_of_row q hg μ.1 hμ, fun i => ?_⟩,
    fun μ ν hne => ⟨schurModule_pairwise q ok hg h hne,
      spechtRep_pairwise q hg (fun e => hne (Subtype.ext e))⟩,
    hP.1, hP.2, schurWeyl_decomposition q m n ok hg⟩
  rw [braid_generator]
  exact spechtRep_T_of_row q hg μ.1 hμ i

end CatLib.QuantumGroup.GL
