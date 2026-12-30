/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:45:51 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.PairForm

/-! # Channel coordinates in normalized splittings -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.TwoDTwo.Matrices
open scoped Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

variable {M : Matrices} {t : ℂ}


/-- The partner involution, preserving the underlying object. -/
def mate (M : Matrices) (t : ℂ) (a : Copy) : Copy := (a.1,M.partner t a.1 a.2)

def χ (M : Matrices) (a : Copy) : ℂ := M.H a.1 a.2 a.2
def β (M : Matrices) (a : Copy) : ℂ := M.B a.1 a.2 a.2
def p (M : Matrices) (t : ℂ) (a : Copy) : ℂ := M.weight t a.1 a.2
def q (M : Matrices) (t : ℂ) (a : Copy) : ℂ := M.Q a.1 (M.partner t a.1 a.2) a.2
def F (M : Matrices) (a b c d : Copy) : ℂ :=
  M.triple (some c) (some d) (some a) (some b)

@[simp] theorem mate_fst (M : Matrices) (t : ℂ) (a : Copy) : (M.mate t a).1 = a.1 := rfl
@[simp] theorem mate_mate (M : Matrices) (t : ℂ) (a : Copy) : M.mate t (M.mate t a) = a := by
  simp [mate,partner_involution]

theorem mate_eq (M : Matrices) (t : ℂ) {a b : Copy} : M.mate t a = b ↔ a = M.mate t b := by
  constructor
  · rintro rfl; simp
  rintro rfl; simp

namespace Normal
variable (s : M.Normal t)
include s

theorem χ_sq (a : Copy) : M.χ a * M.χ a = M.l a.1 := s.H_square _ _
theorem χ_nz (a : Copy) : M.χ a ≠ 0 := s.H_ne _ _
theorem p_sq (a : Copy) : M.p t a * M.p t a = 1 := s.weight_sq _ _
theorem βpq (a : Copy) : M.β a * (M.p t a * M.q t a) = M.l a.1 * M.C := by
  have w := s.Q_row a.1 a.2 a.2
  simp only [ite_true] at w
  exact w

theorem β_nz (a : Copy) : M.β a ≠ 0 :=
  left_ne_zero_of_mul (by rw [s.βpq a]; exact mul_ne_zero (s.laws.l_ne _) s.nz)
theorem q_nz (a : Copy) : M.q t a ≠ 0 :=
  right_ne_zero_of_mul (right_ne_zero_of_mul (by rw [s.βpq a]; exact mul_ne_zero (s.laws.l_ne _) s.nz))

theorem slide_eq (a b : Copy) :
    M.slide (some a) (some b) = if a = b then M.χ a else 0 := by
  split
  · next w => subst b; rfl
  next ne =>
    by_contra n
    obtain ⟨g,i⟩ := a
    obtain ⟨h,j⟩ := b
    have h₁ : g = h := congrArg Prod.fst (s.laws.slide_support _ _ n)
    subst h
    exact n (s.diagonalH g (show j ≠ i by rintro rfl; exact ne rfl))

theorem rotation_eq (a b : Copy) :
    M.triple (some a) none (some b) none = if a = b then M.β a else 0 := by
  split
  · next w => subst b; rfl
  next ne =>
    by_contra n
    obtain ⟨g,i⟩ := a
    obtain ⟨h,j⟩ := b
    have h₁ : h = g := congrArg Prod.fst (s.laws.linked_in (g := g) (i := i) n).1
    subst h
    exact n (s.diagonalB g (show j ≠ i by rintro rfl; exact ne rfl))

theorem column_eq (a b : Copy) :
    M.triple none none (some a) (some b) = if M.mate t a = b then M.p t a else 0 := by
  obtain ⟨g,i⟩ := a
  obtain ⟨h,j⟩ := b
  by_cases d : g = h
  · subst h
    change M.P g i j = _
    rw [s.pairing]
    simp [form,mate,p]
  have k : M.mate t (g,i) ≠ (h,j) := fun e => d (congrArg Prod.fst e)
  rw [ite_eq_right_iff.mpr (fun w => (k w).elim)]
  by_contra n
  exact d (congrArg Prod.fst (s.laws.linked_col n))

theorem row_eq (a b : Copy) :
    M.triple (some a) (some b) none none = if a = M.mate t b then M.q t b else 0 := by
  split
  · next w => subst a; rfl
  next ne =>
    by_contra n
    obtain ⟨g,i⟩ := a
    obtain ⟨h,j⟩ := b
    have d : g = h := congrArg Prod.fst (s.laws.linked_row n)
    subst h
    let k := M.partner t g i
    have neq : k ≠ j := by
      intro e
      exact ne ((M.mate_eq t).mp (Prod.ext rfl e))
    have w := s.Q_row g k j
    rw [ite_eq_right_iff.mpr (fun u => (neq u).elim)] at w
    have v : M.partner t g k = i := M.partner_involution t g i
    rw [v] at w
    exact n ((mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_left
      (s.β_nz (g,k)))).resolve_left (s.weight_ne g k))

end Normal
end CatLib.RankFour.TwoDTwo.Matrices
