/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Hecke/MarkovTrace, Hecke/MarkovFamily, Hecke/MarkovTrace/Proofs.
-/
module

public import CatLib.BraidGroup.Hecke.Tower
public import Mathlib.Algebra.Field.Defs
public import CatLib.BraidGroup.Hecke.OcneanuTrace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CatLib

/-!
# Idempotent generators and Markov traces on the Hecke algebra tower

Over a field `k` and for a parameter `q`, the Hecke algebra with quadratic relation
`g ^ 2 = (q - 1) g + q` is `HeckeAlgebra k (q - 1) q n`.  This file defines its idempotent
generators `e = (q - g) / (1 + q)` and Markov traces on the inductive limit of the tower.
-/

namespace HeckeAlgebra

variable {k : Type*} [Field k]

/-- The idempotent generator `(q - g_i) / (1 + q)` of the Hecke algebra with parameter `q`, where
`g_i` is the generator `T i` of `HeckeAlgebra k (q - 1) q n`.

Convention: `T i` is the generator `g` with `g ^ 2 = (q - 1) g + q`, numbered from 0 (the source's `q^((N+1)/(2N)) σ`); for `q = -1`, where the quotient has no meaning, the value is `0` because `0⁻¹ = 0`.

See more: andersen-ueno-rt-from-cft p.8 -/
def idem (q : k) {n : ℕ} (i : Fin (n - 1)) : HeckeAlgebra k (q - 1) q n :=
  (1 + q)⁻¹ • (q • (1 : HeckeAlgebra k (q - 1) q n) - T (q - 1) q i)

/-- A linear functional `Tr` on the inductive limit of the tower of Hecke algebras with
parameter `q` is a Markov trace when `Tr 1 = 1`, `Tr (x * y) = Tr (y * x)` for all `x` and `y`,
and there is an `η` such that `Tr (x * e) = η * Tr x` whenever `x` comes from the algebra on
`n + 1` strands and `e` is the idempotent of the last generator of the algebra on `n + 2` strands.

Convention: `x` ranges over the source's `H_{n+1}` and the idempotent is its `e_{n+1}`, for every `n ≥ 0`; the tower starts at zero strands, where the algebra is the ground field, as on one strand.

See more: andersen-ueno-rt-from-cft p.15 -/
def IsMarkovTrace (q : k) (Tr : Limit k (q - 1) q →ₗ[k] k) : Prop :=
  Tr 1 = 1 ∧ (∀ x y : Limit k (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
    ∃ η : k, ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x)

end HeckeAlgebra

/-!
# From a compatible family of traces on the tower to a Markov trace on the limit

A family of normalised traces `tr n` on the Hecke algebras `HeckeAlgebra k (q - 1) q n` that is
compatible with the tower maps and multiplies by `z` when the last generator is inserted
induces a Markov trace on the limit, with parameter `η` determined by `z = q - η (1 + q)`.
Conversely a Markov trace restricts to such a family, so for `1 + q ≠ 0` it is determined by its
parameter, which is its value on the first idempotent generator.
-/

namespace HeckeAlgebra

variable {k : Type*} [Field k]

/-- The parameter of a Markov trace is its value on the first idempotent generator: a linear
functional is a Markov trace with the value `η` there exactly when it is normalised, a trace, and
has the Markov property with the factor `η`. -/
theorem isMarkovTrace_and_apply_idem_iff {q η : k} {Tr : Limit k (q - 1) q →ₗ[k] k} :
    IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η ↔
      Tr 1 = 1 ∧ (∀ x y : Limit k (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
        ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
          Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
            η * Tr (toLimit (q - 1) q (n + 1) x) := by
  constructor
  · rintro ⟨⟨h1, ht, η', hm⟩, hη⟩
    have h0 := hm 0 1
    rw [map_one, one_mul, h1, mul_one] at h0
    have e : η' = η := h0.symm.trans hη
    subst e
    exact ⟨h1, ht, hm⟩
  · rintro ⟨h1, ht, hm⟩
    have h0 := hm 0 1
    rw [map_one, one_mul, h1, mul_one] at h0
    exact ⟨⟨h1, ht, η, hm⟩, h0⟩

/-- A family of traces on the stages of the tower with the Markov property for the generators,
with parameter `q - η * (1 + q)`, induces a Markov trace for the idempotent generators, and that
trace takes the value `η` on the first idempotent. -/
theorem isMarkovTrace_liftLinear (q η : k) (hq : 1 + q ≠ 0)
    (tr : ∀ n, HeckeAlgebra k (q - 1) q n →ₗ[k] k)
    (h1 : ∀ n, tr n 1 = 1)
    (hincl : ∀ n x, tr (n + 1) (incl (q - 1) q (Nat.le_succ n) x) = tr n x)
    (htr : ∀ n x y, tr n (x * y) = tr n (y * x))
    (hM : ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (Fin.last n)) =
        (q - η * (1 + q)) * tr (n + 1) x) :
    let Tr := Limit.liftLinear (q - 1) q tr hincl
    IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η := by
  have key : ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * idem q (Fin.last n)) =
        η * tr (n + 1) x := by
    intro n x
    have h := hM n x
    have h' := hincl (n + 1) x
    rw [idem, mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul, h, h',
      smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  let Tr : Limit k (q - 1) q →ₗ[k] k := Limit.liftLinear (q - 1) q tr hincl
  have hTr : ∀ n x, Tr (toLimit (q - 1) q n x) = tr n x := fun n x => rfl
  have markov : ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x) := by
    intro n x
    rw [← toLimit_incl (q - 1) q (Nat.le_succ (n + 1)) x, ← map_mul, hTr, hTr, key, hincl]
  have hone : Tr 1 = 1 := by rw [← map_one (toLimit (q - 1) q 0), hTr, h1]
  refine isMarkovTrace_and_apply_idem_iff.mpr ⟨hone, ?_, markov⟩
  intro x y
  obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
  rw [← map_mul, ← map_mul, hTr, hTr, htr]

/-- Existence on the limit from a compatible Markov family. -/
theorem exists_isMarkovTrace_of_family (q η : k) (hq : 1 + q ≠ 0)
    (tr : ∀ n, HeckeAlgebra k (q - 1) q n →ₗ[k] k)
    (h1 : ∀ n, tr n 1 = 1)
    (hincl : ∀ n x, tr (n + 1) (incl (q - 1) q (Nat.le_succ n) x) = tr n x)
    (htr : ∀ n x y, tr n (x * y) = tr n (y * x))
    (hM : ∀ (n : ℕ) (x : HeckeAlgebra k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (Fin.last n)) =
        (q - η * (1 + q)) * tr (n + 1) x) :
    ∃ Tr : Limit k (q - 1) q →ₗ[k] k,
      IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η :=
  ⟨_, isMarkovTrace_liftLinear q η hq tr h1 hincl htr hM⟩

/-- For `1 + q ≠ 0` the generator is recovered from its idempotent: `g_i = q - (1 + q) e_i`. -/
theorem T_eq_sub_smul_idem (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    T (q - 1) q i = q • (1 : HeckeAlgebra k (q - 1) q n) - (1 + q) • idem q i := by
  rw [idem, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_sub_cancel]

/-- For `1 + q ≠ 0` a Markov trace is determined by its parameter, its value `η` on the first
idempotent generator: its restrictions to the stages of the tower form the family of traces of
Ocneanu with parameter `q - η (1 + q)`, which is unique. -/
theorem IsMarkovTrace.unique {q : k} (hq : 1 + q ≠ 0) {Tr Tr' : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (h' : IsMarkovTrace q Tr')
    (he : Tr (toLimit (q - 1) q 2 (idem q 0)) = Tr' (toLimit (q - 1) q 2 (idem q 0))) :
    Tr = Tr' := by
  have key : ∀ {η : k} {S : Limit k (q - 1) q →ₗ[k] k},
      IsMarkovTrace q S ∧ S (toLimit (q - 1) q 2 (idem q 0)) = η →
      (∀ n, (S.comp (toLimit (q - 1) q n).toLinearMap) 1 = 1) ∧
      (∀ n (x : HeckeAlgebra k (q - 1) q n),
        (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (incl (q - 1) q (Nat.le_succ n) x) =
          (S.comp (toLimit (q - 1) q n).toLinearMap) x) ∧
      (∀ n (x y : HeckeAlgebra k (q - 1) q (n + 1)),
        (S.comp (toLimit (q - 1) q (n + 2)).toLinearMap)
          (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (n := n + 2) (Fin.last n) *
            incl (q - 1) q (Nat.le_succ (n + 1)) y) =
          (q - η * (1 + q)) * (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (x * y)) := by
    intro η S hS
    obtain ⟨hS1, hSt, hSm⟩ := isMarkovTrace_and_apply_idem_iff.mp hS
    refine ⟨fun n => ?_, fun n x => ?_, fun n x y => ?_⟩
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hS1]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toLimit_incl]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, toLimit_incl]
      have h0 : S (toLimit (q - 1) q (n + 1) x *
          toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) * toLimit (q - 1) q (n + 1) y) =
            η * S (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 1) y) := by
        rw [hSt, ← mul_assoc, ← map_mul, hSm, map_mul, hSt]
      rw [T_eq_sub_smul_idem q hq (n := n + 2) (Fin.last n), map_sub, map_smul, map_smul,
        map_one, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_one, map_sub, map_smul, map_smul, h0, smul_eq_mul, smul_eq_mul]
      ring
  obtain ⟨a1, a2, a3⟩ := key ⟨h, he⟩
  obtain ⟨b1, b2, b3⟩ := key ⟨h', rfl⟩
  have hfam := ocneanu_family_unique (q - 1) q
    (q - Tr' (toLimit (q - 1) q 2 (idem q 0)) * (1 + q))
    (fun n => Tr.comp (toLimit (q - 1) q n).toLinearMap)
    (fun n => Tr'.comp (toLimit (q - 1) q n).toLinearMap) a1 b1 a2 b2 a3 b3
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q y
  exact congrArg (fun f : ∀ n, HeckeAlgebra k (q - 1) q n →ₗ[k] k => f n x) hfam

end HeckeAlgebra

/-!
# Existence and uniqueness of Markov traces on the tower of Hecke algebras: proof

The Markov trace with the value `η` on the first idempotent generator is the limit of Ocneanu's
family of traces on the stages of the tower, taken with the parameter `z = q - η * (1 + q)` for
the generators; it is unique because that family is.
-/

namespace HeckeAlgebra

/-- Proof of `HeckeAlgebra.existsUnique_isMarkovTrace`.

Route: the source cites Jones (Ann. of Math. 126, 1987), Theorem 5.1 (Ocneanu's trace on the
tower) and the argument for uniqueness given there: these are
`HeckeAlgebra.exists_ocneanu_family` and `HeckeAlgebra.ocneanu_family_unique`, used with
`z = q - η * (1 + q)`; both rest on the spanning half of the structure theorem for one step of the
tower (Jones 4.1 there): the coordinate map `HeckeAlgebra.Induced.psi` of a stage into families
of elements of the previous stage, with `HeckeAlgebra.Induced.Phi_psi`, which recovers every
element from its coordinates; existence also rests on the conditional expectation
`HeckeAlgebra.Induced.eps`. Departure: these are proved over any commutative ring and for all
parameters through the action on `n + 2` copies of the previous stage rather than through reduced
words of the symmetric group. The passage from the generators `T i` to the idempotents `idem q i`
and to the inductive limit is `HeckeAlgebra.exists_isMarkovTrace_of_family` for existence and
`HeckeAlgebra.IsMarkovTrace.unique` for uniqueness. -/
theorem existsUnique_isMarkovTrace {k : Type*} [Field k] (q : k) (hq : 1 + q ≠ 0) (η : k) :
    ∃! Tr : DirectLimit (HeckeAlgebra k (q - 1) q) (fun _ _ h => incl (q - 1) q h) →ₗ[k] k,
      IsMarkovTrace q Tr ∧
        Tr (DirectLimit.Algebra.of (HeckeAlgebra k (q - 1) q) (fun _ _ h => incl (q - 1) q h) 2
          (idem q 0)) = η := by
  obtain ⟨tr, h1, hincl, htr, hM⟩ := exists_ocneanu_family (q - 1) q (q - η * (1 + q))
  obtain ⟨Tr, hTr, hval⟩ := exists_isMarkovTrace_of_family q η hq tr h1 hincl htr fun n x => by
    have h := hM n x 1
    rwa [map_one, mul_one, mul_one] at h
  exact ⟨Tr, ⟨hTr, hval⟩, fun Tr' h' => h'.1.unique hq hTr (h'.2.trans hval.symm)⟩

end HeckeAlgebra

end CatLib
