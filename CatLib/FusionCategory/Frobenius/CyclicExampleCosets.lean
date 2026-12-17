/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:30:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicExampleGeneration

/-! # Right cosets of partial tensor products in the cyclic example -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CyclicExample
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {n : ℕ} [NeZero n]

/-- Right coset EX. Elements of E act on the left. -/
def coset (E : Set (Label n)) (x : Label n) : Set (Label n) :=
  {z | ∃ y ∈ E, coeff y x z ≠ 0}

theorem sector_coset (s : Finset (Fin n)) (x : Label n) :
    coset (sector s) x = cube x.1 s x.2 := by
  ext z
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨by rw [coeff_grade h,hy.1,zero_add],outside_support hy h⟩
  · intro hz
    have available : ∀ a b, ∃ c, localCoeff c a b = 1 := by decide
    choose c hc using available
    let w : Word n := fun i => if i ∈ s then c (x.2 i) (z.2 i) else 0
    refine ⟨(0,w),⟨rfl,fun i hi => ite_eq_right hi⟩,?_⟩
    suffices coeff (0,w) x z = 1 by rw [this]; decide
    simp only [coeff,zero_add,hz.1,ite_true,shift_zero]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ s
    · simp [w,hi,hc]
    · simp [w,hi,hz.2 i hi,local_laws.leftUnit]

theorem coset_mass (s : Finset (Fin n)) (x : Label n) :
    mass (coset (sector s) x) = 6 ^ s.card * ∏ i ∈ sᶜ, RepS3.degree (x.2 i) ^ 2 := by
  rw [sector_coset,cube_mass]

theorem dim_X : dim (X n) = 2 := by
  rw [dim,degree,Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [X,standard]; rfl
  · intro i _ hi
    simp [X,standard,hi,RepS3.degree]

theorem first_coset : coset (localPart (X n)) (X n) = cube 1 {0} 0 := by
  rw [local_X,sector_coset]
  ext z
  simp only [X,cube,Set.mem_ofPred_eq]
  have e (i : Fin n) (hi : i ∉ ({0} : Finset (Fin n))) : standard {0} i = 0 :=
    ite_eq_right hi
  constructor <;> rintro ⟨hg,h⟩ <;> exact ⟨hg,fun i hi => by rw [h i hi]; simp [e i hi]⟩

theorem first_coset_mass : mass (coset (localPart (X n)) (X n)) = 6 := by
  simp [first_coset,cube_mass,RepS3.degree]

theorem last_coset : coset (localPart (dual (X n))) (X n) = cube 1 {-1} (standard {0}) := by
  rw [local_dual_X,sector_coset]; rfl

theorem last_coset_mass (hn : 2 ≤ n) : mass (coset (localPart (dual (X n))) (X n)) = 24 := by
  have h : (0 : Fin n) ∈ ({-1} : Finset (Fin n))ᶜ := by
    simpa using (neg_ne_zero.mpr (generator_ne_zero hn)).symm
  rw [last_coset,cube_mass,Finset.prod_eq_single_of_mem 0 h]
  · simp [standard]; rfl
  · intro i _ hi
    simp [standard,hi,RepS3.degree]

theorem dual_square_coeff (z : Label n) :
    coeff (dual (X n)) (X n) z = if z ∈ sector {-1} then 1 else 0 := by
  have h := square_coeff (-1 : Fin n) {-1} z
  rw [← dual_X,dual_involutive] at h
  exact h

theorem local_intersection (hn : 2 ≤ n) :
    localPart (X n) ∩ localPart (dual (X n)) = {unit n} := by
  rw [local_X,local_dual_X]
  ext z
  constructor
  · rintro ⟨hx,hy⟩
    apply Prod.ext hx.1
    funext i
    by_cases hi : i = 0
    · exact hy.2 i (by rw [hi,Finset.mem_singleton]; exact (neg_ne_zero.mpr (generator_ne_zero hn)).symm)
    · exact hx.2 i (by simpa)
  · rintro rfl
    exact ⟨(sector_closed _).has_unit,(sector_closed _).has_unit⟩

/-- The part of XX* in the last factor is exactly the unit with multiplicity one. -/
theorem last_multiplicity (hn : 2 ≤ n) {z : Label n} (hz : z ∈ localPart (dual (X n))) :
    coeff (X n) (dual (X n)) z = if z = unit n then 1 else 0 := by
  have h : z ∈ sector {0} ↔ z = unit n := by
    have hi : z ∈ localPart (X n) ∩ localPart (dual (X n)) ↔ z = unit n := by
      rw [local_intersection hn]; rfl
    rwa [Set.mem_inter_iff,and_iff_left hz,local_X] at hi
  rw [X,square_coeff]
  simp only [h]


end CatLib.Frobenius.CyclicExample
