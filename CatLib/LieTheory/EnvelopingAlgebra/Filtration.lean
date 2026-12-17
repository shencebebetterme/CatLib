/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Finiteness.Subalgebra
import all Mathlib.Algebra.Lie.UniversalEnveloping
import all Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace CatLib.LieTheory

open scoped Pointwise

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For generators `e,f,h` in an associative ring satisfying the three
sl₂ relations, twice Kirillov's Casimir commutes with each generator.
The integral normalization avoids division by two. -/
theorem doubledCasimir_commutes {A : Type*} [Ring A] (e f h : A)
    (hef : e * f - f * e = h) (hhe : h * e - e * h = 2 * e)
    (hhf : h * f - f * h = -(2 * f)) :
    let c := 2 * (e * f + f * e) + h ^ 2
    Commute e c ∧ Commute f c ∧ Commute h c := by
  dsimp only
  constructor
  · change e * _ = _ * e
    linear_combination (norm := noncomm_ring) 2 * e * hef + 2 * hef * e - hhe * h - h * hhe
  constructor
  · change f * _ = _ * f
    linear_combination (norm := noncomm_ring) -(2 * f * hef) - 2 * hef * f - hhf * h - h * hhf
  · change h * _ = _ * h
    linear_combination (norm := noncomm_ring) 2 * (hhe * f + e * hhf + hhf * e + f * hhe)

section Derivation

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
/-- Two linear derivations of the enveloping algebra coincide if they agree on all
generators `ι x`. The Leibniz rule then determines them on words (Kirillov, Proposition 5.7). -/
theorem enveloping_derivation_ext (D E : U →ₗ[K] U)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hE : ∀ x y, E (x * y) = E x * y + x * E y)
    (h : ∀ x : L, D (UniversalEnvelopingAlgebra.ι K x) = E (UniversalEnvelopingAlgebra.ι K x)) :
    D = E := by
  have one (F : U →ₗ[K] U) (hF : ∀ x y, F (x * y) = F x * y + x * F y) : F 1 = 0 := by
    have he := hF 1 1
    simp only [one_mul, mul_one] at he
    exact add_left_cancel (show F 1 + F 1 = F 1 + 0 by simpa using he.symm)
  let q := UniversalEnvelopingAlgebra.mkAlgHom K L
  have hq : Function.Surjective q := RingCon.mkₐ_surjective (α := K) _
  ext z
  obtain ⟨t,rfl⟩ := hq z
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, one D hD, one E hE]
  | ι x => exact h x
  | mul a b ha hb => rw [map_mul, hD, hE, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
end Derivation

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- For an abelian Lie algebra `L` over `K`, the enveloping relations and
the symmetric-algebra relations generate the same congruence on the tensor algebra. -/
theorem enveloping_relations_of_abelian [IsLieAbelian L] :
    UniversalEnvelopingAlgebra.ringCon K L = TensorAlgebra.symRingCon K L := by
  change ringConGen (UniversalEnvelopingAlgebra.Rel K L) = ringConGen (TensorAlgebra.SymRel K L)
  apply le_antisymm
  · apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨x, y⟩
    simpa only [trivial_lie_zero L L, map_zero, zero_add] using
      RingCon.le_ringConGen _ _ (TensorAlgebra.SymRel.mul_comm (R := K) y x)
  · apply RingCon.ringConGen_le.mpr
    rintro _ _ ⟨x, y⟩
    simpa only [trivial_lie_zero L L, map_zero, zero_add] using
      RingCon.le_ringConGen _ _ (UniversalEnvelopingAlgebra.Rel.lie_compat (R := K) y x)

/-- When `L` is abelian, the identity on the tensor algebra induces the
algebra isomorphism between its enveloping and symmetric algebras over `K`. -/
noncomputable def abelianEnvelopingEquiv [IsLieAbelian L] :
    UniversalEnvelopingAlgebra K L ≃ₐ[K] SymmetricAlgebra K L :=
  RingCon.congrₐ K (AlgEquiv.refl : TensorAlgebra K L ≃ₐ[K] _)
    (enveloping_relations_of_abelian K L)

/-- An element `z` of the enveloping algebra of `L` lies in the center
exactly when its commutator with each generator from `L` vanishes. -/
theorem enveloping_mem_center_iff (z : UniversalEnvelopingAlgebra K L) :
    z ∈ Subring.center (UniversalEnvelopingAlgebra K L) ↔
      ∀ x : L, ⁅UniversalEnvelopingAlgebra.ι K x, z⁆ = 0 := by
  simp only [Subring.mem_center_iff, Ring.lie_def, sub_eq_zero]
  constructor
  · exact fun hz x => hz _
  · intro hz a
    let q := UniversalEnvelopingAlgebra.mkAlgHom K L
    have hq : Function.Surjective q :=
      RingCon.mkₐ_surjective (α := K) (UniversalEnvelopingAlgebra.ringCon K L)
    obtain ⟨t, rfl⟩ := hq a
    change Commute (q t) z
    induction t using TensorAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r z
    | ι x => exact hz x
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
    | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- The `p`th filtered piece of the enveloping algebra of `L` over `K`.
Its elements are linear combinations of products of at most `p` generators.
Including the unit in each factor permits words of smaller length. -/
def envelopingFiltration (p : ℕ) : Submodule K (UniversalEnvelopingAlgebra K L) :=
  (1 ⊔ (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap.range) ^ p

/-- Multiplying `x` of filtered degree at most `p` by `y` of degree at most
`q` gives filtered degree at most `p + q`. -/
theorem mul_mem_envelopingFiltration {p q : ℕ} {x y : UniversalEnvelopingAlgebra K L}
    (hx : x ∈ envelopingFiltration K L p) (hy : y ∈ envelopingFiltration K L q) :
    x * y ∈ envelopingFiltration K L (p + q) := by
  simpa only [envelopingFiltration, pow_add] using Submodule.mul_mem_mul hx hy

/-- If `L` is finite-dimensional over `K`, the enveloping words of length
at most `p` span a finite-dimensional subspace. This uses finite generation
of products of subspaces and does not require PBW. -/
theorem finite_envelopingFiltration [Module.Finite K L] (p : ℕ) :
    Module.Finite K (envelopingFiltration K L p) := by
  apply Module.Finite.iff_fg.mpr
  exact ((Submodule.fg_of_isUnit isUnit_one).sup
    (Submodule.fg_range (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap)).pow p

/-- The ordered word with exponents `a` for the basis `b` of `L` over `K`.
The list product multiplies the factors in increasing order in `Fin n`. -/
noncomputable def envelopingMonomial {n : ℕ} (b : Module.Basis (Fin n) K L) (a : Fin n → ℕ) :
    UniversalEnvelopingAlgebra K L :=
  (List.ofFn fun i => UniversalEnvelopingAlgebra.ι K (b i) ^ a i).prod

/-- Filtered PBW (Kirillov 5.11). For every finite ordered basis `b`
of `L` over `K`, ordered monomials of degree at most `p` are linearly
independent, and their span in the enveloping algebra is the `p`th filtered piece. -/
def FilteredPBW {n : ℕ} (b : Module.Basis (Fin n) K L) (p : ℕ) : Prop :=
  let word := fun a : {a : Fin n → ℕ // ∑ i, a i ≤ p} => envelopingMonomial K L b a.val
  LinearIndependent K word ∧ Submodule.span K (Set.range word) = envelopingFiltration K L p

/-- The quotient of `L` by `I` is abelian precisely when `I` contains the
derived ideal. Thus this ideal is the smallest one giving an abelian quotient. -/
theorem abelian_quotient_iff_derived_le (I : LieIdeal K L) :
    IsLieAbelian (L ⧸ I) ↔ LieAlgebra.derivedSeries K L 1 ≤ I := by
  change _ ↔ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ≤ I
  rw [LieSubmodule.lie_le_iff]
  constructor
  · intro h x _ y _
    apply LieSubmodule.Quotient.mk_eq_zero'.mp
    exact h.trivial (LieSubmodule.Quotient.mk x) (LieSubmodule.Quotient.mk y)
  · intro h
    constructor
    intro a b
    obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I a
    obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' I b
    exact LieSubmodule.Quotient.mk_eq_zero'.mpr (h x (by simp) y (by simp))

end CatLib.LieTheory
