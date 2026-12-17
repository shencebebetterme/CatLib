/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:44:22 +08:00
-/
module

public import CatLib.GroupTheory.TwinCyclic
public import CatLib.GroupTheory.AbelianThirdCohomology

/-! # Symmetric multipliers split over divisible coefficients

This is Exercise 8.4.13 and the faithfulness step of EGNO 8.4.12. A
symmetric multiplier gives an abelian extension, so its subgroup of
divisible scalars has a retraction. The argument does not require the
grading group to be finite or the multiplier to be normalized.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A] [RootableBy A ℕ]

/-- Every symmetric two-cocycle is the coboundary λ(xy)/(λ(x)λ(y)). -/
theorem exists_gauge_of_symmetric (j : G → G → A)
    (assoc : ∀ x y z, j x y * j (x*y) z = j y z * j x (y*z))
    (symm : ∀ x y, j x y = j y x) :
    ∃ f : G → A, ∀ x y, j x y = f (x*y) / (f x * f y) := by
  have unit (x : G) : j 1 1 = j 1 x := by simpa using assoc 1 1 x
  let α : GroupMultiplier G A :=
    { value := fun x y => j x y / j 1 1
      left := fun x => by rw [← unit x, div_self']
      right := fun x => by rw [symm x 1, ← unit x, div_self']
      assoc := fun x y z => by rw [div_mul_div_comm, div_mul_div_comm, assoc] }
  have comm (u v : α.Extension) : u * v = v * u := by
    apply GroupMultiplier.Extension.ext (mul_comm u.base v.base)
    change u.scalar * v.scalar * (j u.base v.base / _) = v.scalar * u.scalar * (j v.base u.base / _)
    rw [symm u.base v.base, mul_comm u.scalar v.scalar]
  let p : α.Extension →* PUnit.{1} := 1
  have cen : p.ker ≤ Subgroup.center α.Extension := fun x _ => Subgroup.mem_center_iff.mpr fun y => comm y x
  have inj : Function.Injective α.scalarHom := fun _ _ h => congrArg GroupMultiplier.Extension.scalar h
  obtain ⟨r, hr⟩ := exists_retraction_of_cyclic_of_ker_le_center p cen α.scalarHom inj
  refine ⟨fun x => (j 1 1 * r (α.lift x))⁻¹, fun x y => ?_⟩
  have e := congrArg r (α.lift_mul_lift x y)
  rw [map_mul, map_mul, hr] at e
  change _ = (j x y / j 1 1) * _ at e
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [ofMul_mul, ofMul_div, ofMul_inv] at e ⊢
  linear_combination (norm := abel) -e

/-- Two cochains inducing the same associator and braiding change give
isomorphic functor data; the displayed λ uses the ratio convention on p.205. -/
theorem boundary_eq_iff (j l : G → G → A) :
    boundary G A j = boundary G A l ↔
      ∃ f : G → A, ∀ x y, l x y = j x y * (f (x*y) / (f x * f y)) := by
  constructor
  · intro h
    let r x y := l x y / j x y
    have trivial : boundary G A (l/j) = 1 := by rw [map_div, h, div_self']
    have pent x y z := congrArg (fun u : cocycles G A => u.val.1 x y z) trivial
    have bra x y := congrArg (fun u : cocycles G A => u.val.2 x y) trivial
    have assoc x y z : r x y * r (x*y) z = r y z * r x (y*z) := by
      specialize pent x y z
      change (r y z * r x (y*z)) / (r (x*y) z * r x y) = 1 at pent
      simpa only [mul_comm] using (div_eq_one.mp pent).symm
    have symm x y : r x y = r y x := (div_eq_one.mp (bra x y)).symm
    obtain ⟨f, hf⟩ := exists_gauge_of_symmetric r assoc symm
    exact ⟨f, fun x y => by rw [← hf]; simp [r]⟩
  · rintro ⟨f, h⟩
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change associatorCoboundary j x y z = associatorCoboundary l x y z
      apply Additive.ofMul.injective
      simp only [associatorCoboundary, h, ofMul_div, ofMul_mul, mul_assoc]
      abel
    · funext x y
      change j y x / j x y = l y x / l x y
      rw [h y x, h x y, mul_comm y x, mul_comm (f y) (f x), mul_div_mul_right_eq_div]

end CatLib.AbelianThreeCocycle
