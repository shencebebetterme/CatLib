/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchResult

/-! # Sign normalization preserves the scope of Proposition 12.2 -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

private def entrySign (z : ℤ) : ℤ := if z < 0 then -1 else 1

private theorem entrySign_sign (z : ℤ) : Parameters.IsSign (entrySign z) := by
  unfold entrySign
  split <;> simp [Parameters.IsSign]

private theorem entrySign_nonneg (z : ℤ) : 0 ≤ entrySign z * z := by
  unfold entrySign
  split <;> simp_all
  omega

private theorem neg_mem_signedEntries {z n : ℤ} :
    -z ∈ signedEntries n ↔ z ∈ signedEntries n := by
  simp only [mem_signedEntries, abs_neg, Even]
  constructor <;> rintro ⟨h,k,hk⟩
  · exact ⟨h,k+z,by omega⟩
  · exact ⟨h,k-z,by omega⟩

private theorem gauge_admits {p n : Parameters} (h : (signedDomains n).Admits p)
    {x y z : ℤ} (hx : Parameters.IsSign x) (hy : Parameters.IsSign y) (hz : Parameters.IsSign z) :
    (signedDomains n).Admits (p.gauge x y z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simpa [Domains.Admits, Parameters.gauge, neg_mem_signedEntries, signedDomains] using h

private theorem gauge_absolute (p : Parameters) {x y z : ℤ}
    (hx : Parameters.IsSign x) (hy : Parameters.IsSign y) (hz : Parameters.IsSign z) :
    (p.gauge x y z).absolute = p.absolute := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp [Parameters.gauge, Parameters.absolute]

theorem Coefficients.polynomial_injective : Function.Injective Coefficients.polynomial := by
  intro p q h
  have hc (i : ℕ) := congrArg (fun f : Polynomial ℤ => f.coeff i) h
  have hc3 := hc 3
  have hc2 := hc 2
  have hc1 := hc 1
  have hc0 := hc 0
  cases p
  cases q
  norm_num only [Coefficients.polynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    reduceCtorEq, Nat.reduceEqDiff, ite_true, ite_false, add_zero, zero_add] at hc3 hc2 hc1 hc0
  congr

theorem coefficients_gauge (p : Parameters) {x y z : ℤ}
    (hx : Parameters.IsSign x) (hy : Parameters.IsSign y) (hz : Parameters.IsSign z) :
    coefficients (p.gauge x y z).casimir = coefficients p.casimir := by
  let s : Fin 4 → ℤ := ![1,x,y,z]
  let D := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [s,Matrix.cons_val] <;>
      first | rcases hx with rfl | rfl <;> decide | rcases hy with rfl | rfl <;> decide |
        rcases hz with rfl | rfl <;> decide
  apply Coefficients.polynomial_injective
  rw [coefficients_polynomial, coefficients_polynomial, Parameters.gauge_casimir p hx hy hz]
  change (D * p.casimir * D).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDD, Matrix.one_mul]

/-- A signed tensor in any gauge has its actual Casimir polynomial in the
normalized census whenever at least one absolute entry is strictly smaller. -/
theorem mem_signedPolynomials_of_associative {p n : Parameters}
    (ha : Associative p.tensor) (hd : (signedDomains n).Admits p) (hs : p.absolute ≠ n) :
    coefficients p.casimir ∈ signedPolynomials n := by
  let x := entrySign p.a
  let y := entrySign p.b
  let z := entrySign p.c
  have hx := entrySign_sign p.a
  have hy := entrySign_sign p.b
  have hz := entrySign_sign p.c
  let q := p.gauge x y z
  have hq := gauge_admits hd hx hy hz
  have eqs : q.equations := Parameters.gauge_equations ((selfDual_associative_iff ..).mp ha) hx hy hz
  have qa : Associative q.tensor := (selfDual_associative_iff ..).mpr eqs
  have dom : (normalizedSignedDomains n).Admits q := by
    obtain ⟨h₁,h₂,h₃,hrest⟩ := hq
    exact ⟨List.mem_filter.mpr ⟨h₁,decide_eq_true (entrySign_nonneg _)⟩,
      List.mem_filter.mpr ⟨h₂,decide_eq_true (entrySign_nonneg _)⟩,
      List.mem_filter.mpr ⟨h₃,decide_eq_true (entrySign_nonneg _)⟩,hrest⟩
  have strict : q.absolute ≠ n := (gauge_absolute p hx hy hz).symm ▸ hs
  simp only [signedPolynomials, List.mem_eraseDups, List.mem_map, strictSignedTables, List.mem_filter,
    decide_eq_true_eq, mem_search]
  exact ⟨q,⟨⟨dom,qa⟩,strict⟩,coefficients_gauge p hx hy hz⟩

private theorem lift_mem_pairs {inputs : List Parameters} {n : Parameters} {q : Coefficients}
    (hn : n ∈ inputs) (hq : q ∈ signedPolynomials n)
    (hnorm : jointNormTest (coefficients n.casimir) q = true) : (n,q) ∈ survivingPairs inputs :=
  List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,hnorm⟩,rfl⟩⟩

private theorem two_pairs {α β : Type*} {L : List (α × β)} {x a : α} {y b c : β}
    (h : L = [(a,b),(a,c)] ∨ L = [(a,c),(a,b)]) (hm : (x,y) ∈ L) :
    x = a ∧ (y = b ∨ y = c) := by
  rcases h with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm <;> tauto

/-- The norm test leaves exactly the two listed polynomials even for a tensor
presented in arbitrary basis signs. -/
theorem norm_candidates {p n : Parameters} (hn : n ∈ ordinaryFieldCandidates)
    (ha : Associative p.tensor) (hd : (signedDomains n).Admits p) (hs : p.absolute ≠ n)
    (hnorm : jointNormTest (coefficients n.casimir) (coefficients p.casimir) = true) :
    n = finalOrdinary ∧ (coefficients p.casimir = firstSigned ∨ coefficients p.casimir = secondSigned) := by
  exact two_pairs (L := survivingPairs ordinaryFieldCandidates) norm_survivors
    (lift_mem_pairs hn (mem_signedPolynomials_of_associative ha hd hs) hnorm)

end Papers.Rank4
