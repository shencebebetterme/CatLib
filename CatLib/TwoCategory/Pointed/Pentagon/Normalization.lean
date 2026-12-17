/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:38:27 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Basic
public import CatLib.GroupTheory.AssociatorNormalization

/-! # Normalized four-cocycles and normalized comparison cochains

Inserting the identity successively into the first three slots gives a
three-cochain whose coboundary removes all four degeneracies. A change
between normalized cocycles can itself be made normalized by dividing
the comparison cochain by a three-coboundary.
-/

@[expose] public section
namespace CatLib.TwoCategory.Pointed.Pentagon

universe u
variable {G H A : Type*} [Group G] [Group H] [CommGroup A]
  {π ρ : G → G → G → G → A}

/-- Pull back a four-cocycle along `f : H →* G` by precomposition. -/
theorem pullback_cocycle (h : IsFourCocycle π) (f : H →* G) :
    IsFourCocycle (fun a b c d => π (f a) (f b) (f c) (f d)) := by
  intro a b c d e
  simpa only [map_mul] using h (f a) (f b) (f c) (f d) (f e)

/-- The six faces of the differential cancel on a coboundary. -/
theorem cocycle_fourCoboundary (j : G → G → G → A) : IsFourCocycle (fourCoboundary j) := by
  intro a b c d e
  simp only [fourCoboundary, mul_assoc, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  simp only [mul_left_comm, mul_comm]

/-- Multiplying comparison cochains multiplies their pentagon defects. -/
theorem fourCoboundary_mul (j k : G → G → G → A) (a b c d : G) :
    fourCoboundary (fun x y z => j x y z * k x y z) a b c d =
      fourCoboundary j a b c d * fourCoboundary k a b c d := by
  simp only [fourCoboundary, div_mul_div_comm]
  congr 1 <;> ac_rfl

/-- The change of pentagonator `π / δj`. -/
def shift (π : G → G → G → G → A) (j : G → G → G → A) (a b c d : G) :=
  π a b c d / fourCoboundary j a b c d

theorem cocycle_shift (h : IsFourCocycle π) (j : G → G → G → A) :
    IsFourCocycle (shift π j) := by
  intro a b c d e
  simp only [shift, div_mul_div_comm, h a b c d e, cocycle_fourCoboundary j a b c d e]

/-- Every four-cocycle is the product of a normalized one with a coboundary. -/
theorem normalize_four (h : IsFourCocycle π) :
    ∃ ρ, IsFourCocycle ρ ∧ Normalized ρ ∧
      ∃ j, ∀ a b c d, π a b c d = ρ a b c d * fourCoboundary j a b c d := by
  let j₁ (a b c : G) := π 1 a b c
  let p := shift π j₁
  have hp : IsFourCocycle p := cocycle_shift h _
  have p₁ (a b c : G) : p 1 a b c = 1 := by
    have he := h 1 1 a b c
    simp only [one_mul] at he
    have e : π 1 1 (a*b) c * π 1 1 a b = π 1 a b c * π 1 1 a (b*c) :=
      mul_left_cancel (a := π 1 a b c) (by simpa only [mul_assoc] using he.symm)
    simp [p, shift, fourCoboundary, j₁, mul_assoc, e]
  let j₂ (a b c : G) := (p a 1 b c)⁻¹
  let q := shift p j₂
  have hq : IsFourCocycle q := cocycle_shift hp _
  have q₁ (a b c : G) : q 1 a b c = 1 := by
    simp [q, shift, fourCoboundary, j₂, p₁]
  have q₂ (a b c : G) : q a 1 b c = 1 := by
    have he := hp a 1 1 b c
    simp only [one_mul, mul_one, p₁] at he
    have e : p a 1 1 (b*c) = p a 1 b c * p a 1 1 b :=
      mul_left_cancel (a := p a 1 b c) (by simpa only [mul_assoc] using he)
    simp [q, shift, fourCoboundary, j₂, p₁, e, mul_comm]
  let j₃ (a b c : G) := q a b 1 c
  let r := shift q j₃
  have hr : IsFourCocycle r := cocycle_shift hq _
  have r₁ (a b c : G) : r 1 a b c = 1 := by
    simp [r, shift, fourCoboundary, j₃, q₁]
  have r₂ (a b c : G) : r a 1 b c = 1 := by
    simp [r, shift, fourCoboundary, j₃, q₁, q₂]
  have r₃ (a b c : G) : r a b 1 c = 1 := by
    have he := hq a b 1 1 c
    simp only [one_mul, mul_one, q₂] at he
    have e : q a b 1 c = q a b 1 1 := mul_left_cancel (a := q a b 1 c) he
    simp [r, shift, fourCoboundary, j₃, q₂, e]
  have r₄ (a b c : G) : r a b c 1 = 1 := by
    simpa [r₃] using (hr a b c 1 1).symm
  refine ⟨r, hr, ⟨r₁,r₂,r₃,r₄⟩, fun a b c => (j₁ a b c * j₂ a b c) * j₃ a b c, ?_⟩
  intro a b c d
  rw [fourCoboundary_mul, fourCoboundary_mul]
  simp only [r, q, p, shift]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The boundary of a comparison cochain does not see a two-cochain gauge. -/
theorem boundary_div (j : G → G → G → A) (t : G → G → A) :
    fourCoboundary (fun a b c => j a b c / associatorCoboundary t a b c) =
      fourCoboundary j := by
  funext a b c d
  simp only [fourCoboundary, div_mul_div_comm, associatorCoboundary_isCocycle t a b c d]
  have e : associatorCoboundary t b c d * associatorCoboundary t a (b*c) d *
      associatorCoboundary t a b c = associatorCoboundary t a b c *
      associatorCoboundary t a (b*c) d * associatorCoboundary t b c d := by ac_rfl
  rw [e, div_div_div_cancel_right]

/-- A comparison with normalized boundary admits a normalized representative. -/
theorem normalize_comparison (j : G → G → G → A) (n : Normalized (fourCoboundary j)) :
    ∃ k, IsNormalizedAssociator k ∧ fourCoboundary k = fourCoboundary j := by
  let t (a b : G) := j 1 1 b / j a 1 1
  let k (a b c : G) := j a b c / associatorCoboundary t a b c
  have hk : fourCoboundary k = fourCoboundary j := boundary_div j t
  have nk : Normalized (fourCoboundary k) := hk.symm ▸ n
  have e : j 1 1 1 = 1 := by simpa [fourCoboundary, mul_assoc] using n.one_left 1 1 1
  have middle (a b : G) : k a 1 b = 1 := by
    have h := n.one_second a 1 b
    simp only [fourCoboundary, mul_one, one_mul, div_eq_one] at h
    have m : j a 1 b = j a 1 1 * j 1 1 b :=
      mul_left_cancel (a := j a 1 b) (h.symm.trans (by ac_rfl))
    simp [k, associatorCoboundary, t, e, m, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  refine ⟨k, ⟨?_,middle,?_⟩, hk⟩
  · intro a b
    simpa [fourCoboundary, middle] using nk.one_left 1 a b
  · intro a b
    simpa [fourCoboundary, middle] using nk.one_right a b 1

section Classes
variable {G A : Type u} [Group G] [CommGroup A] {π ρ : G → G → G → G → A}

/-- Equality in ordinary group cohomology admits a strictly unital gauge. -/
theorem class_eq_iff (h : IsFourCocycle π) (n : Normalized π)
    (h' : IsFourCocycle ρ) (n' : Normalized ρ) :
    h.cohomologyClass = h'.cohomologyClass ↔
    ∃ j, IsNormalizedAssociator j ∧
      ∀ a b c d, π a b c d = ρ a b c d * fourCoboundary j a b c d := by
  rw [h.cohomologyClass_eq_iff h']
  constructor
  · rintro ⟨j, hj⟩
    have e (a b c d : G) : fourCoboundary j a b c d = π a b c d / ρ a b c d := by
      rw [hj, mul_div_cancel_left]
    have nj : Normalized (fourCoboundary j) := by
      constructor <;> intros <;> simp [e, n.one_left, n.one_second, n.one_third, n.one_right,
        n'.one_left, n'.one_second, n'.one_third, n'.one_right]
    obtain ⟨k, nk, hk⟩ := normalize_comparison j nj
    exact ⟨k, nk, by rw [hk]; exact hj⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j,hj⟩

/-- Each cohomology class admits a normalized multiplicative representative. -/
theorem normalized_representative (ξ : groupCohomology (trivialAssociatorCoefficients G A) 4) :
    ∃ (π : G → G → G → G → A) (h : IsFourCocycle π), Normalized π ∧ h.cohomologyClass = ξ := by
  obtain ⟨ρ,h,rfl⟩ := exists_fourCocycle_of_class ξ
  obtain ⟨π,hπ,n,t⟩ := normalize_four h
  exact ⟨π,hπ,n,((h.cohomologyClass_eq_iff hπ).mpr t).symm⟩

end Classes

end CatLib.TwoCategory.Pointed.Pentagon
