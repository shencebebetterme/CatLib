/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:07:49 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.PentagonStep
public import CatLib.FusionCategory.FSymbol.RootNumerator

/-! # Triangular reconstruction over the ordinary polynomial ring

A proposed normal form may contain a parameter z before we know it is
a root of unity. To verify a reconstruction step we use exponents below
3m, without reducing them modulo m. Consequently the selected equations
hold for every nonzero z. A remaining pentagon may then force zᵐ = 1.
-/

@[expose] public section
namespace FSymbol.RootTerm
open Pentagon

variable {m r : ℕ}

def pair (d : ℕ) (x y : RootTerm m) : RootTerm (3*m) :=
  ⟨d * x.n * y.n, ⟨x.p.val + y.p.val,by omega⟩⟩

def triple (x y z : RootTerm m) : RootTerm (3*m) :=
  ⟨x.n * y.n * z.n, ⟨x.p.val + y.p.val + z.p.val,by omega⟩⟩

/-- Check a single scalar equation without reducing powers. -/
abbrev Polynomial (A : Table r m) (d : ℕ) (u : Entry (Fin r)) :=
  Check (pair d (atCell A u.short₁) (atCell A u.short₂)) fun i =>
    triple (atCell A (u.long₁ i)) (atCell A (u.long₂ i)) (atCell A (u.long₃ i))

theorem Polynomial.holds {A : Table r m} {d : ℕ} {u : Entry (Fin r)}
    (h : Polynomial A d u) (z : ℂ) : u.Holds (atCell (scaled A d z)) := by
  have t := h.eval_eq z
  have e₂ (x y : RootTerm m) : eval z (pair d x y) = d * (eval z x * eval z y) := by
    simp [pair,eval,pow_add]
    ring
  have e₃ (x y v : RootTerm m) : eval z (triple x y v) = eval z x * eval z y * eval z v := by
    simp [triple,eval,pow_add]
    ring
  simp only [e₂,e₃] at t
  have app (p : Cell (Fin r)) : atCell (scaled A d z) p = eval z (atCell A p) / d := rfl
  simp only [Entry.Holds,app,div_mul_div_comm,← Finset.sum_div]
  rw [← t]
  by_cases h0 : (d : ℂ) = 0
  · simp [h0]
  field_simp

abbrev Plan (r : ℕ) := Cell (Fin r) → ℕ × Entry (Fin r)

def nz (A : Table r m) (p : Cell (Fin r)) : Bool := (atCell A p).n != 0

abbrev Solves (A : Table r m) (d : ℕ) (P : Plan r) (p : Cell (Fin r)) :=
  (P p).1 = 0 ∨
    (Determines (fun q => (P q).1) (nz A) p (P p).2 ∧ Polynomial A d (P p).2)

/-- The chosen pentagons determine every positive-rank entry of the
table. Rank-zero entries carry the initial data. -/
theorem reconstruct {A : Table r m} {d : ℕ} {z : ℂ} (hd : d ≠ 0) (hz : z ≠ 0)
    {F : Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → ℂ} (h : Pentagon F)
    (P : Plan r) (solve : ∀ p, Solves A d P p)
    (start : ∀ p, (P p).1 = 0 → atCell F p = atCell (scaled A d z) p) :
    F = scaled A d z := by
  refine h.determined (fun q => (P q).1) (fun q => (P q).2) (nz A) ?_ start ?_
  · intro p
    change (nz A p = true) ↔ eval z (atCell A p) / d ≠ 0
    simp [nz,eval,hz,hd]
  intro p hp
  obtain ⟨solve',poly⟩ := (solve p).resolve_left hp
  exact ⟨solve',poly.holds z⟩

end FSymbol.RootTerm
