/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:10:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SuccessiveLifts

/-! # Spanning a complete module from its successive reductions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {B R J : Type} [CommRing B] [CommRing R]

def partialSums (p : ℕ) (b : ℕ → B) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (p : B)^i * b i

theorem series (p : ℕ) [IsAdicComplete (Ideal.span {(p : B)}) B] (b : ℕ → B) :
    ∃ u : B, ∀ n, (p : B)^n ∣ u - partialSums p b n := by
  have c (n m : ℕ) (h : n ≤ m) : (p : B)^n ∣ partialSums p b m - partialSums p b n := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m he ih =>
      rw [← sub_add_sub_cancel (partialSums p b (m+1)) (partialSums p b m)]
      apply dvd_add _ ih
      unfold partialSums
      rw [Finset.sum_range_succ,add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ he) _
  have pre := IsPrecomplete.prec' (I := Ideal.span {(p : B)}) (partialSums p b)
  simp only [smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at pre
  obtain ⟨u,g⟩ := pre (fun {i j} le => by rw [← dvd_neg,neg_sub]; exact c i j le)
  exact ⟨u,fun n => by rw [← dvd_neg,neg_sub]; exact g n⟩

variable [Fintype J]

def linearForm (e : B →+* R) (v : J → R) (c : J → B) : R := ∑ j, e (c j) * v j

theorem complete_span (p : ℕ) [IsAdicComplete (Ideal.span {(p : B)}) B]
    [IsAdicComplete (Ideal.span {(p : R)}) R] (e : B →+* R) (v : J → R)
    (P : R → Prop) (next : ∀ x, P x → ∃ c, ∃ y, P y ∧ x = linearForm e v c + (p:R)*y)
    (x : R) (hx : P x) : ∃ c, x = linearForm e v c := by
  choose b y hy eq using next
  let u (n : ℕ) : Subtype P := Nat.rec (motive := fun _ => Subtype P) ⟨x,hx⟩
    (fun _ a => ⟨_,hy a.val a.property⟩) n
  let a (j : J) (n : ℕ) := b (u n).val (u n).property j
  have step (n) : (u n).val = linearForm e v (fun j => a j n) + (p:R)*(u (n+1)).val :=
    eq (u n).val (u n).property
  have approx (n : ℕ) :
      x = linearForm e v (fun j => partialSums p (a j) n) + (p:R)^n*(u n).val := by
    induction n with
    | zero => simp [linearForm,partialSums,u]
    | succ n ih =>
      have s : linearForm e v (fun j => partialSums p (a j) (n+1)) =
          linearForm e v (fun j => partialSums p (a j) n) +
          (p:R)^n * linearForm e v (fun j => a j n) := by
        simp [linearForm,partialSums,Finset.sum_range_succ,add_mul,Finset.sum_add_distrib,
          Finset.mul_sum,mul_assoc]
      rw [s,ih,step n]
      ring
  choose c hc using fun j => series p (a j)
  refine ⟨c,?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})]
  simp only [smul_eq_mul,Ideal.mul_top,SModEq.sub_mem,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  intro n
  rw [approx n,← dvd_neg,neg_sub,← sub_sub]
  apply dvd_sub _ (dvd_mul_right _ _)
  unfold linearForm
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← sub_mul,← map_sub]
  exact dvd_mul_of_dvd_left (by simpa using map_dvd e (hc j n)) _

end CatLib.Frobenius.External.Companion.Specialization
