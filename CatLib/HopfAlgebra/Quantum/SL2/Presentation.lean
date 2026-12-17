/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:57:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.QuantumGroup

/-! # The presentation of the quantum group U_q(sl₂) (EGNO 5.6.1)

The book excludes q = ±1. All uses of division below take place in the
fixed scalar d of the defining commutator relation. None of the proofs
needs to cancel its denominator.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open QuantumSL2Generator
variable {k : Type*} [Field k] (q : kˣ)
local notation "U" => QuantumSL2 q

/-- The image of a generator in the quotient algebra. -/
def gen (i : QuantumSL2Generator) : U :=
  RingQuot.mkAlgHom k (Relation q) (FreeAlgebra.ι k i)

local notation "e" => gen q E
local notation "f" => gen q F
local notation "t" => gen q K
local notation "s" => gen q Kinv
local notation "d" => ((q : k) - (q : k)⁻¹)⁻¹

@[simp] theorem K_mul_Kinv : t * s = 1 := by
  simpa only [gen, map_mul, map_one] using RingQuot.mkAlgHom_rel k (Relation.inv_right (q := q))

@[simp] theorem Kinv_mul_K : s * t = 1 := by
  simpa only [gen, map_mul, map_one] using RingQuot.mkAlgHom_rel k (Relation.inv_left (q := q))

theorem conjugate_E : t * e * s = (q : k) ^ 2 • e := by
  simpa only [gen, map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Relation.conjugate_E (q := q))

theorem conjugate_F : t * f * s = (q : k)⁻¹ ^ 2 • f := by
  simpa only [gen, map_mul, map_smul] using RingQuot.mkAlgHom_rel k (Relation.conjugate_F (q := q))

theorem commutator : e * f - f * e = d • (t - s) := by
  simpa only [gen, map_mul, map_sub, map_smul] using
    RingQuot.mkAlgHom_rel k (Relation.commutator (q := q))

/-- Two rearrangements used to cancel the mixed terms in the coproduct. -/
theorem K_mul_F : t * f = (q : k)⁻¹ ^ 2 • (f * t) := by
  rw [← smul_mul_assoc, ← conjugate_F, mul_assoc, Kinv_mul_K, mul_one]

theorem E_mul_Kinv : e * s = (q : k) ^ 2 • (s * e) := by
  rw [← mul_smul_comm, ← conjugate_E, ← mul_assoc, ← mul_assoc, Kinv_mul_K, one_mul]

/-- A map of generators extends when it preserves the defining relations. -/
structure Relations {B : Type*} [Ring B] [Algebra k B] (g : QuantumSL2Generator → B) : Prop where
  inv_right : g K * g Kinv = 1
  inv_left : g Kinv * g K = 1
  conjugate_E : g K * g E * g Kinv = (q : k) ^ 2 • g E
  conjugate_F : g K * g F * g Kinv = (q : k)⁻¹ ^ 2 • g F
  commutator : g E * g F - g F * g E = d • (g K - g Kinv)

variable {B : Type*} [Ring B] [Algebra k B]

/-- The algebra map determined by the four images. -/
def lift (g : QuantumSL2Generator → B) (h : Relations q g) : U →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, by
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_one, FreeAlgebra.lift_ι_apply]
    · exact h.inv_right
    · exact h.inv_left
    · exact h.conjugate_E
    · exact h.conjugate_F
    · exact h.commutator⟩

@[simp] theorem lift_gen (g : QuantumSL2Generator → B) (h : Relations q g)
    (i : QuantumSL2Generator) : lift q g h (gen q i) = g i := by
  rw [gen, lift, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem hom_ext {B : Type*} [Semiring B] [Algebra k B] {a b : U →ₐ[k] B} (h : ∀ i, a (gen q i) = b (gen q i)) : a = b :=
  RingQuot.ringQuot_ext' k a b (FreeAlgebra.hom_ext (funext h))

theorem adjoin_range_gen : Algebra.adjoin k (Set.range (gen q)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (gen q))
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Relation q) x
  change RingQuot.mkAlgHom k (Relation q) a ∈ S
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 i => exact Algebra.subset_adjoin (Set.mem_range_self i)
  | mul _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb

end CatLib.QuantumSL2
