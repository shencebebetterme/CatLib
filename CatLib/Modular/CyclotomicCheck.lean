/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:11:32 +08:00
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

/-! # Certificates for nonvanishing at primitive roots of unity

An integral polynomial vanishing at a primitive root vanishes at
all its conjugates. According to the order modulo four, at least one
of the substitutions X², −X, −X² is a conjugate. A Bézout identity
modulo a nonunit integer excludes each common root.

Coefficients are stored in increasing order, so checking certificates
needs only integer arithmetic. All checks are kernel reductions.
-/

@[expose] public section
namespace CatLib.CyclotomicCheck

abbrev Coeff := List ℤ

def plus : Coeff → Coeff → Coeff
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: plus a b

def times : Coeff → Coeff → Coeff
  | [], _ => []
  | x :: a, b => plus (b.map (x * ·)) (0 :: times a b)

def flip : Coeff → Coeff
  | [] => []
  | x :: a => x :: (flip a).map (-·)

def square : Coeff → Coeff
  | [] => []
  | x :: a => x :: 0 :: square a

def cert (p f s t : Coeff) (m : ℤ) : Bool :=
  (plus [-1] (plus (times s p) (times t f))).all (fun z => z % m == 0)

noncomputable section
open Polynomial
variable (q : ℂ)

def ev : Coeff → ℂ
  | [] => 0
  | x :: a => (x : ℂ) + q * ev a

theorem ev_plus (a b : Coeff) : ev q (plus a b) = ev q a + ev q b := by
  induction a generalizing b with
  | nil => simp [plus,ev]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,ev]
    | cons y b => rw [plus,ev,ev,ev,ih,Int.cast_add]; ring

theorem ev_scale (c : ℤ) (a : Coeff) : ev q (a.map (c * ·)) = (c : ℂ) * ev q a := by
  induction a with
  | nil => simp [ev]
  | cons x a ih => rw [List.map_cons,ev,ev,ih,Int.cast_mul]; ring

theorem ev_neg (a : Coeff) : ev q (a.map (-·)) = -ev q a := by
  simpa using ev_scale q (-1) a

theorem ev_times (a b : Coeff) : ev q (times a b) = ev q a * ev q b := by
  induction a with
  | nil => simp [times,ev]
  | cons x a ih => rw [times,ev_plus,ev_scale,ev,ev,ih,Int.cast_zero]; ring

theorem ev_flip (p : Coeff) : ev q (flip p) = ev (-q) p := by
  induction p with
  | nil => rfl
  | cons x a ih => rw [flip,ev,ev,ev_neg,ih]; ring

theorem ev_square (p : Coeff) : ev q (square p) = ev (q^2) p := by
  induction p with
  | nil => rfl
  | cons x a ih => rw [square,ev,ev,ev,ih,Int.cast_zero]; ring

private def poly : Coeff → Polynomial ℤ
  | [] => 0
  | x :: a => C x + X * poly a

private theorem poly_eq (p : Coeff) : aeval q (poly p) = ev q p := by
  induction p with
  | nil => simp [poly,ev]
  | cons x a ih => simp [poly,ev,ih]

private theorem integral (p : Coeff) (hq : IsIntegral ℤ q) : IsIntegral ℤ (ev q p) := by
  induction p with
  | nil => exact isIntegral_zero
  | cons x a ih => exact (show IsIntegral ℤ (algebraMap ℤ ℂ x) from isIntegral_algebraMap).add (hq.mul ih)

private theorem nonunit (m : ℤ) (hm : 1 < m) (x : ℂ) (hx : IsIntegral ℤ x) (he : m * x = 1) :
    False := by
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hc : x = (((m : ℚ)⁻¹ : ℚ) : ℂ) := by
    rw [Rat.cast_inv,Rat.cast_intCast]
    exact eq_inv_of_mul_eq_one_right he
  rw [hc,isIntegral_ratCast_iff] at hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have h : IsUnit m := by
    rw [isUnit_iff_dvd_one]
    refine ⟨z,?_⟩
    have : (z : ℚ) = (m : ℚ)⁻¹ := hz
    have h' : (1 : ℚ) = (m : ℚ) * (z : ℚ) := by
      rw [this,mul_inv_cancel₀ (by exact_mod_cast (show m ≠ 0 by omega))]
    exact_mod_cast h'
  rw [Int.isUnit_iff] at h
  omega

private theorem div_coeff (m : ℤ) (p : Coeff) (h : p.all (fun z => z % m == 0) = true) :
    m * ev q (p.map (· / m)) = ev q p := by
  rw [← ev_scale,List.map_map]
  congr 1
  refine (List.map_congr_left ?_).trans (List.map_id p)
  intro x hx
  have he := List.all_eq_true.mp h x hx
  exact (mul_comm _ _).trans (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (eq_of_beq he)))

private theorem excludes {q : ℂ} (hq : IsIntegral ℤ q) {p f : Coeff} (s t : Coeff)
    (m : ℤ) (hm : 1 < m) (h : cert p f s t m = true)
    (hp : ev q p = 0) (hf : ev q f = 0) : False := by
  let z := plus [-1] (plus (times s p) (times t f))
  apply nonunit m hm (-ev q (z.map (· / m))) (integral _ _ hq).neg
  rw [mul_neg,div_coeff q m z h]
  simp [z,ev_plus,ev_times,hp,hf,ev]

/-- One of these three substitutions preserves the exact order of a root of unity. -/
theorem primitive_alternative {n : ℕ} {z : ℂ} (hn : 0 < n) (h : IsPrimitiveRoot z n) :
    IsPrimitiveRoot (z^2) n ∨ IsPrimitiveRoot (-z) n ∨ IsPrimitiveRoot (-(z^2)) n := by
  rcases Nat.even_or_odd n with h₀|h₀
  · obtain ⟨m,hm⟩ := h₀
    have hm' : n = 2*m := by omega
    have he : z^m = -1 := by
      have hp := h.pow_of_dvd (p := m) (by omega) (by rw [hm']; exact dvd_mul_left _ _)
      rw [hm',Nat.mul_div_cancel _ (by omega : 0 < m)] at hp
      exact hp.eq_neg_one_of_two_right
    rcases Nat.even_or_odd m with heven|hodd
    · right; left
      have h₁ : Nat.Coprime (m+1) n := by
        rw [hm',Nat.coprime_mul_iff_right,Nat.coprime_two_right,Nat.coprime_self_add_left]
        exact ⟨heven.add_one,by simp⟩
      simpa [pow_succ,he] using h.pow_of_coprime (m+1) h₁
    right; right
    have h₂ : Nat.Coprime (m+2) n := by
      rw [hm',Nat.coprime_mul_iff_right,Nat.coprime_two_right,Nat.coprime_self_add_left,
        Nat.coprime_two_left]
      exact ⟨hodd.add_even (by decide),hodd⟩
    simpa [pow_add,he] using h.pow_of_coprime (m+2) h₂
  exact Or.inl (h.pow_of_coprime 2 (Nat.coprime_two_left.mpr h₀))

def CoprimeCheck (p f : Coeff) : Prop :=
  ∃ (s t : Coeff) (m : ℤ), 1 < m ∧ cert p f s t m = true

theorem nonvanishing {n : ℕ} {z : ℂ} (hn : 0 < n) (h : IsPrimitiveRoot z n) (p : Coeff)
    (hs : CoprimeCheck p (square p)) (hf : CoprimeCheck p (flip p))
    (hb : CoprimeCheck p (square (flip p))) : ev z p ≠ 0 := by
  intro hp
  have hz := h.isIntegral hn
  have conj (w : ℂ) (hw : IsPrimitiveRoot w n) : ev w p = 0 := by
    rw [← poly_eq] at hp ⊢
    have hd := minpoly.isIntegrallyClosed_dvd hz hp
    rw [← cyclotomic_eq_minpoly h hn,cyclotomic_eq_minpoly hw hn] at hd
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hd (minpoly.aeval ℤ w)
  have no (f : Coeff) (hc : CoprimeCheck p f) (he : ev z f = 0) : False := by
    obtain ⟨s,t,m,hm,hc⟩ := hc
    exact excludes hz s t m hm hc hp he
  rcases primitive_alternative hn h with he|he|he
  · exact no _ hs ((ev_square z p).trans (conj _ he))
  · exact no _ hf ((ev_flip z p).trans (conj _ he))
  exact no _ hb ((ev_square z (flip p)).trans ((ev_flip _ p).trans (conj _ he)))

end
end CatLib.CyclotomicCheck
