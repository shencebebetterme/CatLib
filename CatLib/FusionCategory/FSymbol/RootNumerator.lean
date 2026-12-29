/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:57:21 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.AdmissiblePentagon
public import CatLib.FusionCategory.FSymbol.RootTerm

/-! # Multiplicity-free recoupling tables with monomial numerators

A coefficient is an integral multiple of a power of an mth root of unity
divided by a common denominator. Checking the coefficients in the group
ring gives the pentagon and both inverse laws for every choice of root,
including the trivial one.
-/

@[expose] public section
namespace FSymbol.RootTerm

variable {m r : ℕ}

/-- Sum in label order, for reduction in the kernel. -/
def total : (r : ℕ) → (Fin r → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => total n (fun i => f i.castSucc) + f (Fin.last n)

theorem total_eq (f : Fin r → ℤ) : total r f = ∑ i, f i := by
  induction r with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]

abbrev Check (a : RootTerm m) (f : Fin r → RootTerm m) : Prop :=
  ∀ i, a.coeff i = total r (fun j => (f j).coeff i)

theorem Check.eval_eq {a : RootTerm m} {f : Fin r → RootTerm m} (h : Check a f) (z : ℂ) :
    eval z a = ∑ i, eval z (f i) := by
  simp_rw [eval_sum, h, total_eq, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

abbrev Table (r m : ℕ) := Fin r → Fin r → Fin r → Fin r → Fin r → Fin r → RootTerm m

variable (N : Fin r → Fin r → Fin r → Prop) [∀ a b c, Decidable (N a b c)]
    [NeZero m] (A B : Table r m) (d : ℕ)

noncomputable def scaled (A : Table r m) (d : ℕ) (z : ℂ) :=
  fun a b c t x y => eval z (A a b c t x y) / d

abbrev PentagonCheck : Prop :=
  ∀ a b x, N a b x → ∀ c p, N x c p →
    ∀ w e, N p w e → ∀ q, N c w q → ∀ t, N b q t → N a t e →
    Check (mul ⟨d,0⟩ ((A x c w e p q).mul (A a b q e x t)))
      (fun v => ((A a b c p x v).mul (A a v w e p t)).mul (A b c w t v q))

abbrev Rows : Prop :=
  ∀ a b c t x y,
    Check (if x = y ∧ N a b x ∧ N x c t then ⟨(d:ℤ)^2,0⟩ else ⟨0,0⟩)
      (fun i => (A a b c t x i).mul (B a b c t i y))

abbrev Columns : Prop :=
  ∀ a b c t x y,
    Check (if x = y ∧ N b c x ∧ N a x t then ⟨(d:ℤ)^2,0⟩ else ⟨0,0⟩)
      (fun i => (B a b c t x i).mul (A a b c t i y))

variable {N A B d} {z : ℂ}

omit [∀ a b c, Decidable (N a b c)] in
theorem PentagonCheck.pentagon (h : PentagonCheck N A d) (hz : z ^ m = 1)
    (s : Supported N (scaled A d z)) : Pentagon (scaled A d z) := by
  apply s.pentagon_of_admissible
  intro a b c w e x p q t h₁ h₂ h₃ h₄ h₅ h₆
  have v := (h a b x h₁ c p h₂ w e h₃ q h₄ t h₅ h₆).eval_eq z
  have hd : eval z (⟨d,0⟩ : RootTerm m) = d := by simp
  simp only [eval_mul hz, hd] at v
  simp only [scaled, div_mul_div_comm, ← Finset.sum_div]
  rw [← v]
  by_cases h0 : (d : ℂ) = 0
  · simp [h0]
  field_simp

private theorem delta (z : ℂ) (d : ℕ) (p : Prop) [Decidable p] :
    eval z (if p then (⟨(d:ℤ)^2,0⟩ : RootTerm m) else ⟨0,0⟩) =
      (d:ℂ)^2 * (if p then 1 else 0) := by
  split <;> simp

theorem isInverse (rows : Rows N A B d) (cols : Columns N A B d)
    (hd : d ≠ 0) (hz : z ^ m = 1) : IsInverse N (scaled A d z) (scaled B d z) := by
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  constructor
  · intro a b c t x y
    have h := (rows a b c t x y).eval_eq z
    simp only [eval_mul hz, delta] at h
    simp only [scaled, div_mul_div_comm, ← Finset.sum_div]
    rw [← h]
    field_simp
  · intro a b c t x y
    have h := (cols a b c t x y).eval_eq z
    simp only [eval_mul hz, delta] at h
    simp only [scaled, div_mul_div_comm, ← Finset.sum_div]
    rw [← h]
    field_simp

/-- Display small half-integral monomials in their simplified form.
This is also a convenient normal form for comparing scalar equations. -/
noncomputable def half (z : ℂ) (t : RootTerm m) : ℂ :=
  let w := if t.p = 0 then 1 else if t.p.val = 1 then z else z ^ t.p.val
  if t.n = 0 then 0 else if t.n = 2 then w else if t.n = -2 then -w
  else if t.n = 1 then w / 2 else if t.n = -1 then -w / 2 else eval z t / 2

theorem half_eq (z : ℂ) (t : RootTerm m) : half z t = eval z t / 2 := by
  have pow : (if t.p = 0 then 1 else if t.p.val = 1 then z else z ^ t.p.val) = z ^ t.p.val := by
    split
    · rename_i e; rw [e]; simp
    split
    · rename_i e; rw [e]; simp
    rfl
  simp only [half, pow, eval]
  split_ifs with a b c d e <;> first | rfl | norm_num [*]
  all_goals ring

end FSymbol.RootTerm
