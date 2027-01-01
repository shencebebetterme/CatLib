/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:05:23 +08:00
-/
import integrations.gln.PolynomialTerms

/-! # Powers of the two integral operators at an omitted place

The second operator includes the sum of the first q powers of tame
inertia. In its n-th power the exponents run from zero to q^n - 1.

The trace calculation adapts constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451 (Apache 2.0, see LICENSES/gln),
GaloisRepresentations/TameInertia/AveragedTraces.lean.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open ProductFormulaTraceTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {R : Type} [Ring R] {q : ℕ} {E T F : R}

private theorem inertia_blocks (q n : ℕ) (f : ℕ → R) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range q, f (q*j+i) =
      ∑ t ∈ Finset.range (q*n), f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]

private theorem move_power (t : T * E = E * T)
    (b : F * T * E = T^q * F * E) (j : ℕ) :
    F * T^j * E = T^(q*j) * F * E := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.mul_succ,pow_add,← mul_assoc,mul_assoc _ T,t,← mul_assoc,ih,
        mul_assoc _ E,← t,← mul_assoc,mul_assoc _ F,← mul_assoc (T^(q*j)),
        mul_assoc (T^(q*j)) F T,mul_assoc,b]
      simp only [mul_assoc]

theorem inertia_powers (e : E * E = E) (t : T * E = E * T) (a : F * E = E * F)
    (b : F * T * E = T^q * F * E) (n : ℕ) (hn : 1 ≤ n) :
    (F * E)^n = F^n * E ∧
    (∑ i ∈ Finset.range q, T^i * F * E)^n = ∑ i ∈ Finset.range (q^n), T^i * F^n * E := by
  have h := move_power t b
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have f := (show Commute F E from a).pow_left n
    constructor
    · rw [pow_succ',ih.1,pow_succ',mul_assoc,← mul_assoc E,← f.eq]
      simp only [mul_assoc,e]
    rw [pow_succ',ih.2,Finset.mul_sum,pow_succ',pow_succ' F,
      ← inertia_blocks q (q^n) (fun i => T^i * (F * F^n) * E)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have u := (show Commute T E from t).pow_left j
    calc
      _ = T^i * (F * T^j * E) * F^n * E := by
        simp only [← mul_assoc]
        rw [mul_assoc _ E (T^j),← u.eq,← mul_assoc]
      _ = _ := by
        rw [h,add_comm (q*j),pow_add]
        have t : E * (F^n * E) = F^n * E := by rw [← mul_assoc,← f.eq,mul_assoc,e]
        simp only [mul_assoc,t]

open AveragedTraces
variable {l : ℕ} [Fact l.Prime] {d : ℕ} {G : Type} [Group G]

theorem inertia_trace {ι : Type} [Fintype ι] {H P : Subgroup G} {τ φ : G} {Q : ℕ} (hP : P ≤ H) (hτ : τ ∈ H) (hφ : φ ∈ H)
    (hn : ∀ g, g = τ ∨ g = φ → ∀ a ∈ P, g⁻¹ * a * g ∈ P ∧ g * a * g⁻¹ ∈ P)
    (hQ : (τ ^ Q)⁻¹ * (φ * τ * φ⁻¹) ∈ P) (n : ℕ) (hnn : 1 ≤ n) (r : ι → P) (c : PadicAlgClosure₃ l) (hc : c * Fintype.card ι = 1)
    {f : MatrixValuedFunction G (PadicAlgClosure₃ l) d} (hf : IsMultiplicativeOn₄ H f)
    (ha : ∀ a ∈ P, f a * ∑ x, f (r x) = ∑ x, f (r x) ∧ (∑ x, f (r x)) * f a = ∑ x, f (r x)) {e e' : ℕ}
    (b : Matrix (Fin d) (Fin e) (PadicAlgClosure₃ l)) (A : Matrix (Fin e) (Fin e) (PadicAlgClosure₃ l)) (hb : Function.Injective b.mulVec)
    (hr : ∀ v, v ∈ Set.range b.mulVec ↔ (∀ g ∈ P, (f g).mulVec v = v) ∧ (f τ).mulVec v = v) (hA : f φ ^ n * b = b * A)
    (b' : Matrix (Fin d) (Fin e') (PadicAlgClosure₃ l)) (A' : Matrix (Fin e') (Fin e') (PadicAlgClosure₃ l)) (hb' : Function.Injective b'.mulVec)
    (hr' : ∀ v, v ∈ Set.range b'.mulVec ↔ (∀ g ∈ P, (f g)ᵀ.mulVec v = v) ∧ (f τ)ᵀ.mulVec v = v)
    (hA' : (f φ ^ n)ᵀ * b' = b' * A') :
    (let E := c • ∑ x, f (r x)
     ((f φ * E)^n).trace - ((∑ i ∈ Finset.range Q, f τ ^ i * f φ * E)^n).trace) =
        A'.trace - (Q:PadicAlgClosure₃ l)^n * A.trace := by
  let E := c • ∑ x, f (r x)
  have hE : E = c • ∑ x, f (r x) := rfl
  have l1 : ∀ a ∈ P, f a * E = E := fun a h => by rw [hE, Matrix.mul_smul, (ha a h).1]
  have r1 : ∀ a ∈ P, E * f a = E := fun a h => by rw [hE, Matrix.smul_mul, (ha a h).2]
  have l2 : ∀ X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l), (∀ a ∈ P, f a * X = X) → E * X = X := fun X h => by
    rw [hE, Matrix.smul_mul, Finset.sum_mul, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul]
  have r2 : ∀ X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l), (∀ a ∈ P, X * f a = X) → X * E = X := fun X h => by
    rw [hE, Matrix.mul_smul, Finset.mul_sum, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul]
  have cm : ∀ g ∈ H, g = τ ∨ g = φ → f g * E = E * f g := fun g hg h => by
    have a1 := l2 (f g * E) fun a ha => by
      rw [← mul_assoc, ← hf.2 a (hP ha) g hg, show a * g = g * (g⁻¹ * a * g) by group,
        hf.2 g hg _ (hP (hn g h a ha).1), mul_assoc (f g), l1 _ (hn g h a ha).1]
    have a2 := r2 (E * f g) fun a ha => by
      rw [mul_assoc, ← hf.2 g hg a (hP ha), show g * a = (g * a * g⁻¹) * g by group,
        hf.2 _ (hP (hn g h a ha).2) g hg, ← mul_assoc E, r1 _ (hn g h a ha).2]
    rw [← a1, ← mul_assoc, a2]
  have hF := cm φ hφ (Or.inr rfl)
  have v1 : ∀ v, (∀ g ∈ P, (f g).mulVec v = v) ↔ E.mulVec v = v := fun v =>
    ⟨fun h => by
      rw [hE, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul],
     fun h g hg => by rw [← h, Matrix.mulVec_mulVec, l1 g hg]⟩
  have v2 : ∀ v, (∀ g ∈ P, (f g)ᵀ.mulVec v = v) ↔ Eᵀ.mulVec v = v := fun v =>
    ⟨fun h => by
      rw [hE, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul],
     fun h g hg => by rw [← h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, r1 g hg]⟩
  have rel : f φ * f τ * E = f τ ^ Q * f φ * E := by
      rw [← hf.2 φ hφ τ hτ, show φ * τ = τ ^ Q * ((τ ^ Q)⁻¹ * (φ * τ * φ⁻¹) * φ) by group,
        hf.2 _ (H.pow_mem hτ Q) _ (H.mul_mem (hP hQ) hφ), hf.2 _ (hP hQ) φ hφ, hpow hf hτ, mul_assoc (f τ ^ Q),
        mul_assoc (f τ ^ Q), mul_assoc _ (f φ), hF, ← mul_assoc _ E, l1 _ hQ]
  have bq := move_power (cm τ hτ (.inl rfl)) rel
  have fq (k : ℕ) : f φ ^ k * f τ * E = f τ ^ (Q^k) * f φ ^ k * E := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := (show Commute (f φ) E from hF).pow_left k
      rw [pow_succ',pow_succ' Q,mul_assoc (f φ) (f φ^k),mul_assoc (f φ) _ E,ih,mul_assoc _ (f φ ^ k),
        a.eq,← mul_assoc _ E,← mul_assoc,← mul_assoc (f φ) _ E,bq]
      simp only [mul_assoc,← a.eq]
  have hfn := (show Commute (f φ) E from hF).pow_left n
  have p := inertia_powers (l2 E l1) (cm τ hτ (.inl rfl)) hF rel n hnn
  change ((f φ * E)^n).trace - ((∑ i ∈ Finset.range Q, f τ ^ i * f φ * E)^n).trace = _
  rw [p.1,p.2,Matrix.trace_sum,← Nat.cast_pow]
  exact TraceIdentity.main (f τ) (f φ ^ n) E (Q^n) (l2 E l1) (cm τ hτ (.inl rfl)) hfn.eq
    (fq n) b A hb (fun v => by rw [hr,v1]) hA b' A' hb' (fun v => by rw [hr',v2]) hA'

open Lean in
run_cmd do
  for name in [``inertia_powers, ``inertia_trace] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
