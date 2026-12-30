/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:47 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Specialization

/-! # The two unit constraints on a single vacuum channel

We need the left and right unitor formulas at the tensor unit over a
commutative ring. On a one-dimensional vacuum channel each coefficient
is an idempotent by the pentagon, and is a unit by the inverse equations.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules.Recoupling
set_option maxHeartbeats 680000

variable {I : Type z} {M : Type} {R : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing R] (A : N.Recoupling R) {a b : I}
    (h : ∀ i, N.allows a b N.unit i = decide (i = N.unitSlot))
local notation "U" => N.unit
local notation "u" => N.unitSlot
local notation "V" => N.vacuum

include h

private theorem left_vac (p q : Path I M) :
    A.F U a b U p q = if p = (a,u,u) ∧ q = V then A.F U a b U (a,u,u) V else 0 := by
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    rfl
  · rename_i hn
    by_contra he
    obtain ⟨x,i,j⟩ := p
    obtain ⟨y,l,m⟩ := q
    have hs := A.supportF _ _ _ _ _ _ he
    simp [leftValid,rightValid,N.unit_left] at hs
    obtain ⟨⟨⟨rfl,rfl⟩,h₁⟩,h₂,rfl,rfl⟩ := hs
    simp [h] at h₁ h₂
    exact hn (by simp [vacuum,h₁,h₂])

private theorem right_vac (p q : Path I M) :
    A.F a b U U p q = if p = V ∧ q = (b,u,u) then A.F a b U U V (b,u,u) else 0 := by
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    rfl
  · rename_i hn
    by_contra he
    obtain ⟨x,i,j⟩ := p
    obtain ⟨y,l,m⟩ := q
    have hs := A.supportF _ _ _ _ _ _ he
    simp [leftValid,rightValid,N.unit_right] at hs
    obtain ⟨⟨h₁,rfl,rfl⟩,⟨rfl,rfl⟩,h₂⟩ := hs
    simp [h] at h₁ h₂
    exact hn (by simp [vacuum,h₁,h₂])

theorem left_unit_vacuum (p q : Path I M) :
    A.F U a b U p q = if p = (a,u,u) ∧ q = V then 1 else 0 := by
  let x := A.F U a b U (a,u,u) V
  have unit : IsUnit x := by
    have hv : N.leftValid U a b U (a,u,u) := by simp [leftValid,N.unit_left,h]
    have e := A.rows U a b U (a,u,u) (a,u,u)
    rw [ite_eq_left ⟨rfl,hv⟩,Finset.sum_eq_single V] at e
    · exact IsUnit.of_mul_eq_one _ e
    · intro q _ hq
      rw [A.left_vac h]
      simp [hq]
    · simp
  have ht (q : Path I M) :
      A.F U U a a V q = if q = (a,u,u) then 1 else 0 :=
    A.triangle U a a u (by simp [N.unit_left]) q
  have h₀ : A.F U U U U V V = 1 := by
    simpa [vacuum] using A.triangle U U U u (by simp [N.unit_left]) V
  have sq : x * x = x := by
    have e := A.pentagon U U a b U U a U U u u u u u u
    rw [Finset.sum_eq_single (a,u,u),Finset.sum_eq_single u] at e
    · rw [Finset.sum_eq_single u] at e
      · simpa [ht,h₀,vacuum,x] using e
      · intro i _ hi
        rw [A.left_vac h]
        simp [vacuum,hi]
      · simp
    · intro i _ hi
      rw [A.left_vac h]
      simp [vacuum,hi]
    · simp
    · intro q _ hq
      simp [ht,hq]
    · simp
  have hx := unit.mul_right_cancel (sq.trans (one_mul x).symm)
  rw [A.left_vac h,show A.F U a b U (a,u,u) V = 1 from hx]

theorem right_unit_vacuum (p q : Path I M) :
    A.F a b U U p q = if p = V ∧ q = (b,u,u) then 1 else 0 := by
  let x := A.F a b U U V (b,u,u)
  have unit : IsUnit x := by
    have hv : N.leftValid a b U U V := by simp [leftValid,N.unit_left,h]
    have e := A.rows a b U U V V
    rw [ite_eq_left ⟨rfl,hv⟩,Finset.sum_eq_single (b,u,u)] at e
    · exact IsUnit.of_mul_eq_one _ e
    · intro q _ hq
      rw [A.right_vac h]
      simp [hq]
    · simp
  have ht : A.F b U U b (b,u,u) V = 1 := by
    simpa [vacuum] using A.triangle b U b u (by simp [N.unit_right]) V
  have h₀ (q : Path I M) : A.F U U U U V q = if q = V then 1 else 0 :=
    A.triangle U U U u (by simp [N.unit_left]) q
  have sq : x * x = x := by
    have e := A.pentagon a b U U U U U U b u u u u u u
    rw [Finset.sum_eq_single (b,u,u),Finset.sum_eq_single u] at e
    · rw [Finset.sum_eq_single u] at e
      · simpa [ht,h₀,vacuum,x] using e
      · intro i _ hi
        rw [A.right_vac h]
        simp [vacuum,hi]
      · simp
    · intro i _ hi
      simp [A.right_vac h V (b,i,u),hi]
    · simp
    · intro q _ hq
      simp [A.right_vac h V q,hq]
    · simp
  have hx := unit.mul_right_cancel (sq.trans (one_mul x).symm)
  rw [A.right_vac h,show A.F a b U U V (b,u,u) = 1 from hx]

end CatLib.FusionMultiplicity.Rules.Recoupling
