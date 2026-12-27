/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TemperleyLieb/JonesWenzl, Lemmas/TemperleyLieb/Clasp, Lemmas/TemperleyLieb/JonesWenzl, TemperleyLieb/JonesWenzl/Proofs.
-/
module

public import CatLib.TemperleyLieb.Algebra
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import CatLib.TemperleyLieb.Generators
public import CatLib.TemperleyLieb.WenzlRecursion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-
Jones–Wenzl idempotents of the Temperley–Lieb algebras: internal clasps, Wenzl's recursion and
the characterisation by the generators.
-/

namespace CatLib.TemperleyLieb

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- An internal clasp of size `n`: an element `P` of the Temperley–Lieb algebra on `n` strands
whose coefficient at the identity diagram is `1` and whose product `P * D` with every basis
diagram `D` other than the identity is zero.

See more: kuperberg-spiders p.8
Convention: the source's clasp is an idempotent, tacitly nonzero, annihilating the basis diagrams other than `1`; here idempotency is a consequence: annihilation gives `P * P = c • P` with `c` the coefficient of `P` at `1`, and `c = 1` is asked; over a field `c = 1` says that `P` is a nonzero idempotent. -/
def IsInternalClasp (P : TL k δ n) : Prop :=
  TL.eps k δ n P = 1 ∧ ∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → P * TL.basis k δ n D = 0

/-- The Jones–Wenzl elements of the Temperley–Lieb algebras, given by Wenzl's recursion: the
elements on zero and on one strand are `1`, and the element on `n + 2` strands is
`J - (Δ n / Δ (n + 1)) • (J * e * J)`, where `J` is the element on `n + 1` strands with one more
strand added on the right, `e` is the last generator of the algebra on `n + 2` strands, and
`Δ j` is the value at the loop value `δ` of the `j`-th Chebyshev polynomial `S`, so that
`Δ 0 = 1`, `Δ 1 = δ` and `Δ (j + 2) = δ * Δ (j + 1) - Δ j`.

See more: costantino-le-stated-skein p.26
See more: costantino-le-stated-skein p.27
Convention: at the source's loop value, minus the quantum integer 2, `Δ j` is `(-1) ^ j` times the quantum integer `j + 1`, so `-(Δ n / Δ (n + 1))` is its quotient of the quantum integers `n + 1` and `n + 2`; the quotient is taken as `0` when `Δ (n + 1)` is not a unit; on zero strands the element is `1`. -/
noncomputable def jonesWenzl (k : Type u) [CommRing k] (δ : k) : (n : ℕ) → TL k δ n
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) -
      ((Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
        (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) *
          TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)))

/-- A Jones–Wenzl idempotent of the Temperley–Lieb algebra on `n` strands: an idempotent that
differs from `1` by an element of the two-sided ideal spanned by the generators and whose
products with every generator, on either side, are zero.

See more: standard textbooks
Convention: zero is excluded by asking that `f - 1` lie in the ideal of the generators, that is, that the coefficient of `f` at the identity diagram be `1`; over a field this is the same as `f ≠ 0` for an idempotent annihilated by the generators. -/
def IsJonesWenzlIdempotent (f : TL k δ n) : Prop :=
  f * f = f ∧ f - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = TL.gen k δ i hi} ∧
    ∀ i hi, TL.gen k δ i hi * f = 0 ∧ f * TL.gen k δ i hi = 0

end CatLib.TemperleyLieb

/-!
# Clasps and Wenzl's recursion in the Temperley–Lieb algebras

An element of the Temperley–Lieb algebra with coefficient `1` at the identity diagram that is
annihilated by the other basis diagrams from one side absorbs multiplication from both sides, is
unique, idempotent, and differs from `1` by an element of the ideal of the generators. Any family
of elements that satisfies Wenzl's recursion consists of such elements as long as the
denominators of the recursion are invertible.

The statements are about arbitrary elements and families, so that they apply to every notion
defined on top of them.
-/

namespace CatLib.TemperleyLieb

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- If the basis vector of a diagram other than the identity is the unit, the ring of scalars is
trivial and every element vanishes. -/
theorem eq_zero_of_basis_eq_one {D : Diagram n n} (hD : D ≠ Diagram.id n)
    (h : basis k δ n D = 1) (x : TL k δ n) : x = 0 := by
  have h1 := congrArg (eps k δ n) h
  rw [eps_basis, ite_eq_right hD, eps_one] at h1
  rw [← one_smul k x, ← h1, zero_smul]

/-- The basis vector of a diagram is the unit only for the identity diagram, unless everything
vanishes: a basis vector different from the unit belongs to a diagram other than the identity. -/
theorem ne_id_of_basis_ne_one {D : Diagram n n} (h : basis k δ n D ≠ 1) : D ≠ Diagram.id n := by
  rintro rfl
  exact h basis_id

/-- An element annihilated on the right by the generators is annihilated on the right by every
basis diagram other than the identity. -/
theorem mul_basis_eq_zero_of_mul_gen {P : TL k δ n} (h : ∀ i hi, P * gen k δ i hi = 0)
    {D : Diagram n n} (hD : D ≠ Diagram.id n) : P * basis k δ n D = 0 := by
  obtain ⟨i, hi, x, hx⟩ := exists_gen_mul_eq_basis (k := k) (δ := δ) hD
  rw [hx, ← mul_assoc, h i hi, zero_mul]

/-- An element annihilated on the left by the generators is annihilated on the left by every
basis diagram other than the identity. -/
theorem basis_mul_eq_zero_of_gen_mul {P : TL k δ n} (h : ∀ i hi, gen k δ i hi * P = 0)
    {D : Diagram n n} (hD : D ≠ Diagram.id n) : basis k δ n D * P = 0 := by
  obtain ⟨i, hi, x, hx⟩ := exists_mul_gen_eq_basis (k := k) (δ := δ) hD
  rw [hx, mul_assoc, h i hi, mul_zero]

/-- Every element differs from its coefficient at the identity diagram by an element of the
two-sided ideal spanned by the generators. -/
theorem sub_eps_smul_one_mem_span (x : TL k δ n) :
    x - eps k δ n x • (1 : TL k δ n) ∈
      TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi} := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy =>
    have : x + y - eps k δ n (x + y) • (1 : TL k δ n) =
        (x - eps k δ n x • (1 : TL k δ n)) + (y - eps k δ n y • (1 : TL k δ n)) := by
      rw [map_add, add_smul]; abel
    rw [this]
    exact TwoSidedIdeal.add_mem _ hx hy
  | smul r x hx =>
    have : r • x - eps k δ n (r • x) • (1 : TL k δ n) =
        algebraMap k (TL k δ n) r * (x - eps k δ n x • (1 : TL k δ n)) := by
      rw [map_smul, smul_eq_mul, mul_smul, mul_sub, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [this]
    exact TwoSidedIdeal.mul_mem_left _ _ _ hx
  | basis D =>
    by_cases hD : D = Diagram.id n
    · rw [eps_basis, ite_eq_left hD, hD, basis_id, one_smul, sub_self]
      exact TwoSidedIdeal.zero_mem _
    · rw [eps_basis, ite_eq_right hD, zero_smul, sub_zero]
      obtain ⟨i, hi, y, hy⟩ := exists_gen_mul_eq_basis (k := k) (δ := δ) hD
      rw [hy]
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.subset_span ⟨i, hi, rfl⟩)

section Clasp

variable {P : TL k δ n}

/-- A clasp absorbs right multiplication. -/
theorem clasp_mul (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) (x : TL k δ n) :
    P * x = eps k δ n x • P :=
  Absorbing.mul_eq_coord_smul (basis k δ n) (Diagram.id n) basis_id P hkill x

/-- The left-handed form of `clasp_mul`. -/
theorem mul_clasp (hkill : ∀ D, D ≠ Diagram.id n → basis k δ n D * P = 0) (x : TL k δ n) :
    x * P = eps k δ n x • P :=
  Absorbing.mul_eq_coord_smul_left (basis k δ n) (Diagram.id n) basis_id P hkill x

/-- A clasp is annihilated from the left as well by the basis diagrams other than the
identity. -/
theorem basis_mul_clasp (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : basis k δ n D * P = 0 :=
  Absorbing.left_kill (basis k δ n) (Diagram.id n) (flip (k := k) (δ := δ) (n := n)).toLinearMap
    Diagram.flip basis_id flip_mul flip_basis (Diagram.flip_id n) Diagram.flip_flip P hP hkill D hD

/-- Two clasps are equal. -/
theorem clasp_unique (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) {Q : TL k δ n}
    (hQ : eps k δ n Q = 1) (hQkill : ∀ D, D ≠ Diagram.id n → Q * basis k δ n D = 0) : Q = P :=
  Absorbing.unique (basis k δ n) (Diagram.id n) (flip (k := k) (δ := δ) (n := n)).toLinearMap
    Diagram.flip basis_id flip_mul flip_basis (Diagram.flip_id n) Diagram.flip_flip P Q hP hkill
    hQ hQkill

/-- A clasp is idempotent. -/
theorem clasp_idempotent (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) : P * P = P :=
  Absorbing.idempotent (basis k δ n) (Diagram.id n) basis_id P hP hkill

/-- A clasp is fixed by the reflection. -/
theorem flip_clasp (hP : eps k δ n P = 1)
    (hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0) : flip P = P :=
  Absorbing.anti_eq_self (basis k δ n) (Diagram.id n)
    (flip (k := k) (δ := δ) (n := n)).toLinearMap Diagram.flip basis_id flip_mul flip_basis
    (Diagram.flip_id n) Diagram.flip_flip P hP hkill

/-- A clasp differs from `1` by an element of the two-sided ideal spanned by the generators. -/
theorem clasp_sub_one_mem_span (hP : eps k δ n P = 1) :
    P - 1 ∈ TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi} := by
  have := sub_eps_smul_one_mem_span P
  rwa [hP, one_smul] at this

/-- An element annihilated on the right by every basis vector other than the unit is
annihilated by the basis vector of every diagram other than the identity (the two conditions
differ only when the ring of scalars is trivial, and then everything vanishes). -/
theorem mul_basis_eq_zero_of_ne_one
    (h : ∀ D : Diagram n n, basis k δ n D ≠ 1 → P * basis k δ n D = 0) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : P * basis k δ n D = 0 := by
  by_cases h1 : basis k δ n D = 1
  · exact eq_zero_of_basis_eq_one hD h1 _
  · exact h D h1

/-- The two descriptions of a clasp agree: coefficient `1` at the identity diagram and
annihilation on the right by the other basis vectors, or an idempotent that differs from `1` by
an element of the ideal of the generators and is annihilated by the generators on both sides. -/
theorem clasp_iff (P : TL k δ n) :
    (eps k δ n P = 1 ∧ ∀ D : Diagram n n, basis k δ n D ≠ 1 → P * basis k δ n D = 0) ↔
      (P * P = P ∧ P - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = gen k δ i hi} ∧
        ∀ i hi, gen k δ i hi * P = 0 ∧ P * gen k δ i hi = 0) := by
  constructor
  · rintro ⟨hε, h⟩
    have hkill : ∀ D, D ≠ Diagram.id n → P * basis k δ n D = 0 :=
      fun D hD => mul_basis_eq_zero_of_ne_one h hD
    refine ⟨clasp_idempotent hε hkill, clasp_sub_one_mem_span hε, fun i hi => ⟨?_, ?_⟩⟩
    · rw [gen_eq]
      exact basis_mul_clasp hε hkill (Diagram.cupCap_ne_id i hi)
    · rw [gen_eq]
      exact hkill _ (Diagram.cupCap_ne_id i hi)
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, fun D hD =>
      mul_basis_eq_zero_of_mul_gen (fun i hi => (h3 i hi).2) (ne_id_of_basis_ne_one hD)⟩
    have h := eps_eq_zero_of_mem_span h2
    rwa [map_sub, eps_one, sub_eq_zero] at h

end Clasp

section Wenzl

variable (f : ∀ n, TL k δ n) (c : ℕ → k)

/-- The elements of a family that satisfies Wenzl's recursion differ from `1` by an element of
the two-sided ideal spanned by the generators; no invertibility is needed. -/
theorem wenzl_sub_one_mem_span (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ) : f m - 1 ∈ TwoSidedIdeal.span {y : TL k δ m | ∃ i hi, y = gen k δ i hi} := by
  rw [← gens_eq]
  exact WenzlRecursion.sub_one_mem_span (addStrandHom k δ)
    (fun m => gen k δ m (Nat.lt_succ_self (m + 1))) f c hf0 hf1 hf m

/-- The elements of a family that satisfies Wenzl's recursion have coefficient `1` at the
identity diagram; no invertibility is needed. -/
theorem wenzl_eps (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ) : eps k δ m (f m) = 1 := by
  have h := eps_eq_zero_of_mem_span (wenzl_sub_one_mem_span f c hf0 hf1 hf m)
  rwa [map_sub, eps_one, sub_eq_zero] at h

/-- **Wenzl's recursion.** If the coefficients of the recursion are the quotients
`Δ j / Δ (j + 1)` of consecutive values of the Chebyshev polynomials `S` at the loop value, and
`Δ 1, …, Δ (m - 1)` are invertible, then the `m`-th element is an idempotent annihilated on both
sides by every generator. -/
theorem wenzl_idempotent_and_annihilated (hf0 : f 0 = 1) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n + 2) = addStrand k δ (n + 1) (f (n + 1)) -
      c n • (addStrand k δ (n + 1) (f (n + 1)) * gen k δ n (Nat.lt_succ_self (n + 1)) *
        addStrand k δ (n + 1) (f (n + 1))))
    (m : ℕ)
    (hc : ∀ j : ℕ, j + 1 < m → IsUnit ((Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ) ∧
      c j * (Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ =
        (Polynomial.Chebyshev.S k (j : ℤ)).eval δ) :
    f m * f m = f m ∧ ∀ i hi, f m * gen k δ i hi = 0 ∧ gen k δ i hi * f m = 0 := by
  have key := WenzlRecursion.idempotent_and_annihilated (addStrandHom k δ)
    (fun m => gen k δ m (Nat.lt_succ_self (m + 1))) δ
    (fun j : ℕ => (Polynomial.Chebyshev.S k (j : ℤ)).eval δ) f c
    (fun n => gen_mul_self n _)
    (fun n => by
      rw [addStrandHom_apply, addStrand_gen]
      exact gen_mul_gen_mul_gen (n + 1) n _ _ (Or.inr rfl))
    (fun n x => gen_mul_addStrand_addStrand x)
    (by simp) (by simp)
    (fun n => by
      have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; exact rfl
      have e' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; exact rfl
      rw [e, e', Polynomial.Chebyshev.S_add_two]
      simp)
    hf0 hf1 hf m hc
  rw [gens_eq] at key
  exact ⟨key.1, fun i hi => key.2 _ ⟨i, hi, rfl⟩⟩

end Wenzl

end TL

end CatLib.TemperleyLieb

section

/-!
# The Jones–Wenzl elements

Properties of the elements `jonesWenzl k δ n` given by Wenzl's recursion: they have coefficient
`1` at the identity diagram and differ from `1` by an element of the ideal of the generators for
every loop value; when the Chebyshev values `Δ 0, …, Δ (n - 1)` at the loop value are invertible,
the `n`-th element is an idempotent annihilated by the generators and by every basis diagram
other than the identity, it absorbs products, it is an internal clasp and a Jones–Wenzl
idempotent, and every internal clasp equals it.
-/

namespace CatLib.TemperleyLieb

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The Jones–Wenzl element on no strands is `1`. -/
theorem jonesWenzl_zero : jonesWenzl k δ 0 = 1 := rfl

/-- The Jones–Wenzl element on one strand is `1`. -/
theorem jonesWenzl_one : jonesWenzl k δ 1 = 1 := rfl

/-- Wenzl's recursion, as a rewriting rule. -/
theorem jonesWenzl_add_two (n : ℕ) :
    jonesWenzl k δ (n + 2) = TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) -
      ((Polynomial.Chebyshev.S k n).eval δ *
          Ring.inverse ((Polynomial.Chebyshev.S k (n + 1)).eval δ)) •
        (TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1)) *
          TL.gen k δ n (Nat.lt_succ_self (n + 1)) *
          TL.addStrand k δ (n + 1) (jonesWenzl k δ (n + 1))) :=
  rfl

/-- The elements of Wenzl's recursion differ from `1` by an element of the ideal of the
generators, whatever the loop value. -/
theorem jonesWenzl_sub_one_mem_span (δ : k) (n : ℕ) :
    jonesWenzl k δ n - 1 ∈ TwoSidedIdeal.span {x : TL k δ n | ∃ i hi, x = TL.gen k δ i hi} :=
  TL.wenzl_sub_one_mem_span (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n

/-- The elements of Wenzl's recursion have coefficient `1` at the identity diagram, whatever the
loop value. -/
theorem eps_jonesWenzl (δ : k) (n : ℕ) : TL.eps k δ n (jonesWenzl k δ n) = 1 :=
  TL.wenzl_eps (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n

section Invertible

variable (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ))

include hΔ

/-- Wenzl's recursion gives idempotents annihilated by the generators as long as the
denominators are invertible. -/
theorem jonesWenzl_idempotent_and_annihilated :
    jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n ∧
      ∀ i hi, jonesWenzl k δ n * TL.gen k δ i hi = 0 ∧ TL.gen k δ i hi * jonesWenzl k δ n = 0 :=
  TL.wenzl_idempotent_and_annihilated (jonesWenzl k δ)
    (fun j : ℕ => (Polynomial.Chebyshev.S k j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S k (j + 1)).eval δ)) rfl rfl (fun _ => rfl) n
    (fun j hj => by
      have hu : IsUnit ((Polynomial.Chebyshev.S k ((j + 1 : ℕ) : ℤ)).eval δ) := hΔ (j + 1) hj
      refine ⟨hu, ?_⟩
      have e : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; exact rfl
      rw [e] at hu ⊢
      rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one])

/-- The Jones–Wenzl element is an idempotent. -/
theorem jonesWenzl_mul_self : jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n :=
  (jonesWenzl_idempotent_and_annihilated hΔ).1

/-- The Jones–Wenzl element is annihilated on the right by every generator. -/
theorem jonesWenzl_mul_gen (i : ℕ) (hi : i + 1 < n) : jonesWenzl k δ n * TL.gen k δ i hi = 0 :=
  ((jonesWenzl_idempotent_and_annihilated hΔ).2 i hi).1

/-- The Jones–Wenzl element is annihilated on the left by every generator. -/
theorem gen_mul_jonesWenzl (i : ℕ) (hi : i + 1 < n) : TL.gen k δ i hi * jonesWenzl k δ n = 0 :=
  ((jonesWenzl_idempotent_and_annihilated hΔ).2 i hi).2

/-- The Jones–Wenzl element is annihilated on the right by every basis diagram other than the
identity. -/
theorem jonesWenzl_mul_basis {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    jonesWenzl k δ n * TL.basis k δ n D = 0 :=
  TL.mul_basis_eq_zero_of_mul_gen (jonesWenzl_mul_gen hΔ) hD

/-- The Jones–Wenzl element is annihilated on the left by every basis diagram other than the
identity. -/
theorem basis_mul_jonesWenzl {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    TL.basis k δ n D * jonesWenzl k δ n = 0 :=
  TL.basis_mul_eq_zero_of_gen_mul (gen_mul_jonesWenzl hΔ) hD

/-- The Jones–Wenzl element absorbs right multiplication. -/
theorem jonesWenzl_mul (x : TL k δ n) : jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n :=
  TL.clasp_mul (fun _ hD => jonesWenzl_mul_basis hΔ hD) x

/-- The Jones–Wenzl element absorbs left multiplication. -/
theorem mul_jonesWenzl (x : TL k δ n) : x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n :=
  TL.mul_clasp (fun _ hD => basis_mul_jonesWenzl hΔ hD) x

/-- The Jones–Wenzl element is fixed by the reflection. -/
theorem flip_jonesWenzl : TL.flip (jonesWenzl k δ n) = jonesWenzl k δ n :=
  TL.flip_clasp (eps_jonesWenzl δ n) (fun _ hD => jonesWenzl_mul_basis hΔ hD)

/-- The Jones–Wenzl element is an internal clasp. -/
theorem isInternalClasp_jonesWenzl : IsInternalClasp (jonesWenzl k δ n) :=
  ⟨eps_jonesWenzl δ n, fun _ hD => jonesWenzl_mul_basis hΔ (TL.ne_id_of_basis_ne_one hD)⟩

/-- The Jones–Wenzl element is a Jones–Wenzl idempotent. -/
theorem isJonesWenzlIdempotent_jonesWenzl : IsJonesWenzlIdempotent (jonesWenzl k δ n) :=
  ⟨jonesWenzl_mul_self hΔ, jonesWenzl_sub_one_mem_span δ n,
    fun i hi => ⟨gen_mul_jonesWenzl hΔ i hi, jonesWenzl_mul_gen hΔ i hi⟩⟩

end Invertible

/-- An internal clasp is annihilated on the right by every basis diagram other than the
identity (also when the ring of scalars is trivial). -/
theorem IsInternalClasp.mul_basis {P : TL k δ n} (hP : IsInternalClasp P) {D : Diagram n n}
    (hD : D ≠ Diagram.id n) : P * TL.basis k δ n D = 0 :=
  TL.mul_basis_eq_zero_of_ne_one hP.2 hD

/-- Internal clasps and Jones–Wenzl idempotents are the same elements. -/
theorem isInternalClasp_iff_isJonesWenzlIdempotent (P : TL k δ n) :
    IsInternalClasp P ↔ IsJonesWenzlIdempotent P :=
  TL.clasp_iff P

/-- Two internal clasps of the same size are equal. -/
theorem IsInternalClasp.eq {P Q : TL k δ n} (hP : IsInternalClasp P) (hQ : IsInternalClasp Q) :
    Q = P :=
  TL.clasp_unique hP.1 (fun _ hD => hP.mul_basis hD) hQ.1 (fun _ hD => hQ.mul_basis hD)

end CatLib.TemperleyLieb

end

section

/-!
# Values of the rescaled Chebyshev polynomials `S` at `2 cos (π / m)`

`S k (2 cos θ) * sin θ = sin ((k + 1) θ)`, so `S k (2 cos (π / m))` does not vanish while
`k + 1 < m`. These are, up to sign, the quantum integers `[k + 1]` at `q = exp (π i / m)`.
-/

namespace CatLib.TemperleyLieb
namespace ChebyshevValues

open Polynomial

/-- `S k (2 cos θ) ≠ 0` over the reals when `0 < θ` and `(k + 1) θ < π`. -/
theorem eval_S_two_mul_cos_ne_zero (θ : ℝ) (k : ℕ) (h0 : 0 < θ) (h1 : (k + 1) * θ < Real.pi) :
    (Chebyshev.S ℝ k).eval (2 * Real.cos θ) ≠ 0 := by
  intro h
  have key := Chebyshev.S_two_mul_real_cos θ (k : ℤ)
  rw [h, zero_mul] at key
  have hpos : 0 < Real.sin (((k : ℤ) + 1 : ℝ) * θ) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · push_cast; positivity
    · push_cast; exact h1
  rw [← key] at hpos
  exact lt_irrefl _ hpos

/-- `S k (2 cos (π / m)) ≠ 0` over the reals when `k + 1 < m`. -/
theorem eval_S_real_ne_zero (m k : ℕ) (h : k + 1 < m) :
    (Chebyshev.S ℝ k).eval (2 * Real.cos (Real.pi / m)) ≠ 0 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply eval_S_two_mul_cos_ne_zero
  · positivity
  · have : ((k : ℝ) + 1) < m := by exact_mod_cast h
    calc ((k : ℝ) + 1) * (Real.pi / m) = Real.pi * (((k : ℝ) + 1) / m) := by ring
      _ < Real.pi * 1 := by
        apply mul_lt_mul_of_pos_left _ Real.pi_pos
        rw [div_lt_one hm]; exact this
      _ = Real.pi := mul_one _

/-- `S k (2 cos (π / m)) ≠ 0` over the complex numbers when `k + 1 < m`. -/
theorem eval_S_complex_ne_zero (m k : ℕ) (h : k + 1 < m) :
    (Chebyshev.S ℂ k).eval (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ) ≠ 0 := by
  rw [← Chebyshev.complex_ofReal_eval_S]
  exact_mod_cast eval_S_real_ne_zero m k h

/-- `S k (2 cos (π / m))` is a unit of `ℂ` when `k + 1 < m`. -/
theorem isUnit_eval_S_complex (m k : ℕ) (h : k + 1 < m) :
    IsUnit ((Chebyshev.S ℂ k).eval (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ)) :=
  isUnit_iff_ne_zero.2 (eval_S_complex_ne_zero m k h)

end ChebyshevValues
end CatLib.TemperleyLieb

end

/-
Proofs of the statements on Jones–Wenzl idempotents.
-/

namespace CatLib.TemperleyLieb

universe u

/-- Route: the published proof is by induction on Wenzl's recursion (idempotency and the
vanishing of the products with the generators: `jonesWenzl_idempotent_and_annihilated`, from
`TL.wenzl_idempotent_and_annihilated` and `WenzlRecursion.idempotent_and_annihilated`), followed
by the observation that an element killed by the generators is killed by every basis diagram
with a cup or a cap (`TL.mul_basis_eq_zero_of_mul_gen`, `TL.basis_mul_eq_zero_of_gen_mul`) and
hence absorbs products (`TL.clasp_mul`, `TL.mul_clasp`). The coefficient at the identity diagram
is read off from the recursion (`eps_jonesWenzl`). Departure: the loop value is any element of a
commutative ring for which the Chebyshev values `Δ 0, …, Δ (n - 1)` are invertible, and `n = 0`
is allowed. -/
theorem jonesWenzl_absorbing {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    TL.eps k δ n (jonesWenzl k δ n) = 1 ∧
      (∀ x : TL k δ n, jonesWenzl k δ n * x = TL.eps k δ n x • jonesWenzl k δ n ∧
        x * jonesWenzl k δ n = TL.eps k δ n x • jonesWenzl k δ n) ∧
      (∀ D : Diagram n n, TL.basis k δ n D ≠ 1 →
        jonesWenzl k δ n * TL.basis k δ n D = 0 ∧ TL.basis k δ n D * jonesWenzl k δ n = 0) ∧
      jonesWenzl k δ n * jonesWenzl k δ n = jonesWenzl k δ n :=
  ⟨eps_jonesWenzl δ n, fun x => ⟨jonesWenzl_mul hΔ x, mul_jonesWenzl hΔ x⟩,
    fun _ hD => ⟨jonesWenzl_mul_basis hΔ (TL.ne_id_of_basis_ne_one hD),
      basis_mul_jonesWenzl hΔ (TL.ne_id_of_basis_ne_one hD)⟩,
    jonesWenzl_mul_self hΔ⟩

/-- Route: Kuperberg's argument. Right multiplication by the clasp and the map
`x ↦ ε(x) P` agree on the diagram basis (`TL.clasp_mul`, from `Absorbing.mul_eq_coord_smul`); the
reflection of the clasp is a left-handed clasp, and a right-handed and a left-handed clasp are
equal (`Absorbing.eq_of_right_of_left`), which gives uniqueness (`IsInternalClasp.eq`, from
`TL.clasp_unique`), and the annihilation from the left (`TL.basis_mul_clasp`). Departure: the
statement that the clasp is a Jones–Wenzl idempotent
(`isInternalClasp_iff_isJonesWenzlIdempotent`) uses that every basis diagram other than the
identity is a multiple of a generator over any ring (`TL.exists_gen_mul_eq_basis`). -/
theorem isInternalClasp_absorbing_unique {k : Type u} [CommRing k] (δ : k) (n : ℕ)
    (P : TL k δ n) (hP : IsInternalClasp P) :
    (∀ x : TL k δ n, P * x = TL.eps k δ n x • P) ∧
      ((∀ D : Diagram n n, TL.basis k δ n D ≠ 1 → TL.basis k δ n D * P = 0) ∧
        ∀ x : TL k δ n, x * P = TL.eps k δ n x • P) ∧
      ((∀ P' : TL k δ n, IsInternalClasp P' → P' = P) ∧ IsJonesWenzlIdempotent P) ∧
      P * P = P := by
  have hε := hP.1
  have hkill : ∀ D, D ≠ Diagram.id n → P * TL.basis k δ n D = 0 := fun D hD => hP.mul_basis hD
  have hleft : ∀ D, D ≠ Diagram.id n → TL.basis k δ n D * P = 0 :=
    fun D hD => TL.basis_mul_clasp hε hkill hD
  exact ⟨TL.clasp_mul hkill, ⟨fun D hD => hleft D (TL.ne_id_of_basis_ne_one hD),
    TL.mul_clasp hleft⟩, ⟨fun P' hP' => hP.eq hP',
      (isInternalClasp_iff_isJonesWenzlIdempotent P).1 hP⟩,
    TL.clasp_idempotent hε hkill⟩

/-- Route: existence is Wenzl's recursion (`isJonesWenzlIdempotent_jonesWenzl`): its denominators
are the values `S j (2 cos (π / m))` `= sin ((j + 1) π / m) / sin (π / m)`, which do not vanish
for `j + 1 < m` (`ChebyshevValues.isUnit_eval_S_complex`). Uniqueness: an idempotent of this kind
is a clasp (`isInternalClasp_iff_isJonesWenzlIdempotent`) and clasps are unique
(`IsInternalClasp.eq`). -/
theorem existsUnique_isJonesWenzlIdempotent (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : n < m) :
    ∃! f : TL ℂ ((2 * Real.cos (Real.pi / m) : ℝ) : ℂ) n, IsJonesWenzlIdempotent f := by
  have _ := hm
  have hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval
      (((2 * Real.cos (Real.pi / m) : ℝ)) : ℂ)) :=
    fun j hj => ChebyshevValues.isUnit_eval_S_complex m j (by omega)
  refine ⟨jonesWenzl ℂ _ n, isJonesWenzlIdempotent_jonesWenzl hΔ, fun g hg => ?_⟩
  exact (isInternalClasp_jonesWenzl hΔ).eq
    ((isInternalClasp_iff_isJonesWenzlIdempotent g).2 hg)

end CatLib.TemperleyLieb
