/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:54:08 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.VacuumUnitality

/-! # Equality of snake coefficients over an arbitrary commutative ring

Apply the pentagon to four alternating factors `a,b,a,b` with total output
the tensor unit, and contract the last three factors against the inverse
associator on `b,a,b`. Orthogonality collapses the long path. The unit
constraints collapse the short path.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules.Recoupling
set_option maxHeartbeats 830000

variable {I : Type z} {M : Type} {R : Type z} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing R] (A : N.Recoupling R) {a b : I}

omit [DecidableEq I] [DecidableEq M] in
private theorem contract (f : Path I M → M → R) (g : Path I M → M → Path I M → R)
    (h : Path I M → R) :
    (∑ q, ∑ v, f q v * ∑ w, g q v w * h w) =
      ∑ w, (∑ q, ∑ v, f q v * g q v w) * h w := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

local notation "U" => N.unit
local notation "u" => N.unitSlot
local notation "V" => N.vacuum

/-- No field or rigidity assumption is needed for equality of the two
contractions when the chosen vacuum slot is unique on each side. -/
theorem vacuum_contraction
    (hab : ∀ i, N.allows a b U i = decide (i = u))
    (hba : ∀ i, N.allows b a U i = decide (i = u)) :
    A.G b a b b V V = A.F a b a a V V := by
  let f (q : Path I M) (v : M) := A.F a b a a V q * A.F a q.1 b U (a,q.2.2,u) (b,v,u)
  let g (q : Path I M) (v : M) (w : Path I M) := A.F b a b b (q.1,q.2.1,v) w
  let h (w : Path I M) := A.G b a b b V w
  have hl : (∑ q, ∑ v, f q v * ∑ w, g q v w * h w) = A.F a b a a V V := by
    simp only [g,h,A.rows]
    rw [Finset.sum_eq_single V]
    · rw [Finset.sum_eq_single u]
      · have h₀ : A.F a U b U (a,u,u) (b,u,u) = 1 := by
          simpa using A.triangle a b U u (by simp [hab]) (b,u,u)
        simp [f,leftValid,N.unit_left,hba,h₀]
      · intro v _ hv
        simp [vacuum,hv]
      · simp
    · rintro ⟨x,i,j⟩ _ hn
      apply Finset.sum_eq_zero
      intro v _
      by_cases hx : x = U
      · subst x
        have zero : A.F a b a a V (U,i,j) = 0 := by
          by_contra he
          have hv := (A.supportF _ _ _ _ _ _ he).2
          simp [rightValid,hba,N.unit_right] at hv
          exact hn (by simp [vacuum,hv.1,hv.2])
        simp [f,zero]
      · simp [vacuum,hx]
    · simp
  have hp (w : Path I M) :
      (∑ q, ∑ v, f q v * g q v w) =
        ∑ l, A.F U a b U (a,u,u) (w.1,w.2.1,l) * A.F a b w.1 U (U,u,l) (b,w.2.2,u) :=
    A.pentagon a b a b U U a w.1 b u u u w.2.1 w.2.2 u
  rw [contract] at hl
  rw [← hl,Finset.sum_eq_single V]
  · rw [hp,Finset.sum_eq_single u]
    · simp [A.left_unit_vacuum hab,A.right_unit_vacuum hab,h]
    · intro i _ hi
      simp [A.left_unit_vacuum hab,vacuum,hi]
    · simp
  · rintro ⟨x,i,j⟩ _ hn
    rw [hp]
    by_cases hx : x = U
    · subst x
      have aux (l : M) :
          A.F U a b U (a,u,u) (U,i,l) * A.F a b U U (U,u,l) (b,j,u) = 0 := by
        simp [A.left_unit_vacuum hab,A.right_unit_vacuum hab,vacuum,mul_ite]
        grind
      simp [aux]
    · simp [A.left_unit_vacuum hab,vacuum,hx]
  · simp

/-- An involution with one vacuum channel and invertible forward vacuum
entries already gives a rigid form over any commutative ring. The reverse
snake equation follows from the pentagon by vacuum contraction. -/
def rigidFormOfUnit (d : I → I) (hd : Function.Involutive d)
    (hv : ∀ a i, N.allows (d a) a N.unit i = decide (i = N.unitSlot))
    (h : ∀ a, IsUnit (A.F a (d a) a a N.vacuum N.vacuum)) : N.RigidForm R where
  data := A
  dual := d
  invol := hd
  uniqueVac := hv
  invertible := h
  snake a := A.vacuum_contraction (by simpa only [hd a] using hv (d a)) (hv a)

end CatLib.FusionMultiplicity.Rules.Recoupling
