/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:35:45 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.RecouplingCochain

/-! # The five scalar faces of the pentagon differential -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates

variable {I M R : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing R]

def long (F G H : Triple I M R) : Quad I M R := fun a b c d e x y s t i j r l m n =>
  ∑ q : Path I M, ∑ v : M, F a b c y (x,i,j) q * G a q.1 d e (y,q.2.2,r) (t,v,n) *
    H b c d t (q.1,q.2.1,v) (s,l,m)

def short (F G : Triple I M R) : Quad I M R := fun a b c d e x y s t i j r l m n =>
  ∑ g : M, F x c d e (y,j,r) (s,l,g) * G a b s e (x,i,g) (t,m,n)

/-- Linearization of the pentagon at `F` in the direction `B`. -/
def differential (F B : Triple I M R) : Quad I M R :=
  long B F F + long F B F + long F F B - (short B F + short F B)

theorem supported_long {F G H : Triple I M R} (hF : Admissible N F)
    (hG : Admissible N G) (hH : Admissible N H) : Supported N (long F G H) := by
  intro a b c d e x y s t i j r l m n h
  by_contra he
  apply h
  apply Finset.sum_eq_zero
  intro q _
  apply Finset.sum_eq_zero
  intro v _
  by_contra hn
  have h₁ := hF _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have h₂ := hG _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
  have h₃ := hH _ _ _ _ _ _ (right_ne_zero_of_mul hn)
  simp only [Rules.leftValid,Rules.rightValid,Bool.and_eq_true] at h₁ h₂ h₃
  exact he ⟨h₁.1.1,h₁.1.2,h₂.1.2,h₃.2.1,h₃.2.2,h₂.2.2⟩

omit [Fintype I] in
theorem supported_short {F G : Triple I M R} (hF : Admissible N F)
    (hG : Admissible N G) : Supported N (short F G) := by
  intro a b c d e x y s t i j r l m n h
  by_contra he
  apply h
  apply Finset.sum_eq_zero
  intro g _
  by_contra hn
  have h₁ := hF _ _ _ _ _ _ (left_ne_zero_of_mul hn)
  have h₂ := hG _ _ _ _ _ _ (right_ne_zero_of_mul hn)
  simp only [Rules.leftValid,Rules.rightValid,Bool.and_eq_true] at h₁ h₂
  exact he ⟨h₂.1.1,h₁.1.1,h₁.1.2,h₁.2.1,h₂.2.1,h₂.2.2⟩

omit [Fintype I] [Fintype M] in
theorem Supported.combine {P Q : Quad I M R} (hP : Supported N P) (hQ : Supported N Q)
    (op : R → R → R) (hz : op 0 0 = 0) :
    Supported N (fun a b c d e x y s t i j r l m n =>
      op (P a b c d e x y s t i j r l m n) (Q a b c d e x y s t i j r l m n)) := by
  intro a b c d e x y s t i j r l m n h
  by_contra he
  apply h
  dsimp only
  rw [not_ne_iff.mp (mt (hP a b c d e x y s t i j r l m n) he),
      not_ne_iff.mp (mt (hQ a b c d e x y s t i j r l m n) he),hz]

omit [Fintype I] [Fintype M] in
theorem Supported.add {P Q : Quad I M R} (hP : Supported N P) (hQ : Supported N Q) :
    Supported N (P + Q) := hP.combine hQ (· + ·) (zero_add _)

omit [Fintype I] [Fintype M] in
theorem Supported.sub {P Q : Quad I M R} (hP : Supported N P) (hQ : Supported N Q) :
    Supported N (P - Q) := hP.combine hQ (· - ·) (sub_self _)

theorem supported_defect {F : Triple I M R} (h : Admissible N F) : Supported N (defect F) :=
  (supported_long h h h).sub (supported_short h h)

theorem supported_differential {F B : Triple I M R} (h : Admissible N F) (g : Admissible N B) :
    Supported N (differential F B) :=
  (((supported_long g h h).add (supported_long h g h)).add (supported_long h h g)).sub
    ((supported_short g h).add (supported_short h g))

end CatLib.FusionMultiplicity.PentagonCoordinates
