/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:38:27 +08:00
-/
module

public import CatLib.FusionRing.Sphericalization.FactorBound

/-! # Complete finite enumeration of monic integer factors

Integral coefficient vectors inside Mignotte's box are multiplied by
integer convolution. The finite test enumerates every positive-degree
monic divisor, including products of irreducibles and repeated factors.
-/

@[expose] public section
namespace CatLib.SignedTensorSearch.MonicData
open Polynomial

def interval (B : ℕ) : List ℤ :=
  (List.range (2*B+1)).map fun (i : ℕ) => (i:ℤ)-B

private theorem mem_interval {B : ℕ} {z : ℤ} : z ∈ interval B ↔ z.natAbs ≤ B := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,h,rfl⟩
    omega
  · intro h
    exact ⟨(z+B).toNat,by omega,by omega⟩

def vectors (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (interval B).flatMap fun a => (vectors B n).map (a::·)

private theorem mem_vectors (B d : ℕ) (v : List ℤ) :
    v ∈ vectors B d ↔ v.length=d ∧ ∀ a ∈ v, a.natAbs≤B := by
  induction d generalizing v with
  | zero => cases v <;> simp [vectors]
  | succ d ih =>
    cases v with
    | nil => simp [vectors]
    | cons a v =>
      simp only [vectors,List.mem_flatMap,List.mem_map,List.cons.injEq,existsAndEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons,mem_interval]
      rw [ih]
      tauto

def rows (d B : ℕ) : List MonicData := (vectors B d).map MonicData.mk

private theorem mem_rows {d B : ℕ} {q : MonicData} :
    q ∈ rows d B ↔ q.degree=d ∧ ∀ a ∈ q.lower, a.natAbs≤B := by
  obtain ⟨v⟩ := q
  simp [rows,degree,mem_vectors]

/-- Exact coefficient comparison for a proposed monic factor and cofactor. -/
def productTest (f h q : MonicData) : Bool :=
  decide (f.degree+h.degree=q.degree) && (List.range (q.degree+1)).all fun i =>
    decide ((∑ jk ∈ Finset.antidiagonal i, f.coeff jk.1*h.coeff jk.2)=q.coeff i)

theorem productTest_iff (f h q : MonicData) :
    productTest f h q=true ↔ f.polynomial*h.polynomial=q.polynomial := by
  simp only [productTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  have d : (f.polynomial*h.polynomial).natDegree=f.degree+h.degree := by
    rw [natDegree_mul f.monic.ne_zero h.monic.ne_zero,f.natDegree_polynomial,h.natDegree_polynomial]
  constructor
  · rintro ⟨deg,coef⟩
    ext i
    by_cases hi : i≤q.degree
    · simpa only [coeff_mul,coeff_polynomial] using coef i (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (p:=f.polynomial*h.polynomial) (d.trans deg ▸ by omega),
        coeff_eq_zero_of_natDegree_lt (p:=q.polynomial) (q.natDegree_polynomial ▸ by omega)]
  · intro prod
    refine ⟨d.symm.trans (prod ▸ q.natDegree_polynomial),fun i _ => ?_⟩
    simpa only [coeff_mul,coeff_polynomial] using congrArg (fun p : ℤ[X] => p.coeff i) prod

/-- The coefficient row of a monic integer polynomial. -/
noncomputable def ofPolynomial (p : ℤ[X]) : MonicData :=
  ⟨List.ofFn fun i : Fin p.natDegree => p.coeff i⟩

private theorem coefficient_index (v : List ℤ) (i : ℕ) (hi : i<v.length) :
    coefficient v i=v[i] := by
  induction v generalizing i with
  | nil => simp at hi
  | cons a v ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi)

@[simp] theorem ofPolynomial_degree (p : ℤ[X]) : (ofPolynomial p).degree=p.natDegree := by
  simp [ofPolynomial,degree]

theorem ofPolynomial_polynomial {p : ℤ[X]} (m : p.Monic) : (ofPolynomial p).polynomial=p := by
  ext i
  rw [coeff_polynomial]
  by_cases hi : i<p.natDegree
  · change coefficient (List.ofFn fun j : Fin p.natDegree => p.coeff j) i=_
    rw [coefficient_index _ i (by simpa using hi),List.getElem_ofFn]
  · by_cases eq : i=p.natDegree
    · subst i
      rw [m.coeff_natDegree,← coeff_polynomial,← show (ofPolynomial p).polynomial.natDegree=p.natDegree by simp]
      exact (ofPolynomial p).monic.coeff_natDegree
    · have above : (ofPolynomial p).polynomial.natDegree < i := by simp; omega
      rw [← coeff_polynomial,coeff_eq_zero_of_natDegree_lt above,coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem ofPolynomial_mem {p : ℤ[X]} (q : MonicData) (mon : p.Monic) (div : p ∣ q.polynomial) :
    ofPolynomial p ∈ rows p.natDegree q.factorBound := by
  refine mem_rows.mpr ⟨ofPolynomial_degree p,?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact coefficient_le_factorBound q mon div i

/-- All positive-degree monic divisors. Each possible degree is paired only
with complementary factors of the required degree. -/
def factors (q : MonicData) : List MonicData :=
  (List.range q.degree).flatMap fun j =>
    (rows (j+1) q.factorBound).filter fun p =>
      (rows (q.degree-(j+1)) q.factorBound).any fun h => productTest p h q

theorem factors_complete (q : MonicData) : FactorCertificate q.polynomial q.factors := by
  intro p
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨j,_,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨box,h⟩ := List.mem_filter.mp hv
    obtain ⟨w,_,prod⟩ := List.any_eq_true.mp h
    have deg := (mem_rows.mp box).1
    exact ⟨v.monic,by simp [deg],⟨w.polynomial,((productTest_iff ..).mp prod).symm⟩⟩
  · rintro ⟨m,pos,div⟩
    obtain ⟨h,mul⟩ := div
    have hm : h.Monic := m.of_mul_monic_left (mul ▸ q.monic)
    have de : p.natDegree+h.natDegree=q.degree := by
      rw [← q.natDegree_polynomial,mul,natDegree_mul m.ne_zero hm.ne_zero]
    have pd := ofPolynomial_mem q m (show p ∣ q.polynomial from ⟨h,mul⟩)
    have hd := ofPolynomial_mem q hm (show h ∣ q.polynomial from ⟨p,mul.trans (mul_comm ..)⟩)
    refine ⟨ofPolynomial p,List.mem_flatMap.mpr ⟨p.natDegree-1,List.mem_range.mpr (by omega),?_⟩,
      ofPolynomial_polynomial m⟩
    rw [show p.natDegree-1+1=p.natDegree by omega]
    refine List.mem_filter.mpr ⟨pd,List.any_eq_true.mpr ⟨ofPolynomial h,?_,?_⟩⟩
    · rwa [show q.degree-p.natDegree=h.natDegree by omega]
    · rw [productTest_iff,ofPolynomial_polynomial m,ofPolynomial_polynomial hm,mul]

end CatLib.SignedTensorSearch.MonicData
