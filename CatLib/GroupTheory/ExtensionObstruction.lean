/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:17:12 +08:00
-/
module

public import CatLib.GroupTheory.SelfDualExtension

/-! # The obstruction on the two-torsion of the quotient -/

@[expose] public section
noncomputable section
namespace CatLib
open ExtensionH2 ScalarCocycle Multiplicative
open scoped Classical
universe u
variable {B k : Type u} [CommGroup B] [Field k]
  {j l : scalarCocycles B (B →* kˣ)} {t : B → B → kˣ}
set_option maxHeartbeats 800000

abbrev twoTorsion (B : Type*) [CommGroup B] := (powMonoidHom (α := B) 2).ker

theorem square_root_character [Finite B] [IsAlgClosed k] [CharZero k]
    (χ : B →* kˣ) (h : ∀ x : twoTorsion B, χ x = 1) :
    ∃ ψ : B →* kˣ, ∀ x, ψ x ^ 2 = χ x := by
  let f := powMonoidHom (α := B) 2
  let F := f.rangeRestrict
  have le : F.ker ≤ χ.ker := by
    intro x hx
    exact h ⟨x,congrArg Subtype.val (show F x = 1 from hx)⟩
  obtain ⟨r,hr⟩ := f.rangeRestrict_surjective.hasRightInverse
  let c := F.liftOfRightInverse r hr ⟨χ,le⟩
  obtain ⟨ψ,e⟩ := MonoidHom.domRestrict_surjective k f.range c
  refine ⟨ψ,fun x => ?_⟩
  rw [← map_pow]
  exact (DFunLike.congr_fun e (F x)).trans (F.liftOfRightInverse_comp_apply r hr ⟨χ,le⟩ x)

namespace SectionPairing
variable (h : SectionPairing j t)
include h

theorem multiplier (x y z : B) :
    t x y / j.val x y (x*y) * (t (x*y) z / j.val (x*y) z (x*y*z)) =
    t y z / j.val y z (y*z) * (t x (y*z) / j.val x (y*z) (x*(y*z))) := by
  have a := h.mul x y z
  have b := h.mul_right x y z
  have e : j.val (x*y) z * j.val x y = j.val y z * j.val x (y*z) := law j x y z
  have r := DFunLike.congr_fun e (x*y*z)
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  replace r := congrArg Additive.ofMul r
  simp only [MonoidHom.mul_apply,map_mul,ofMul_mul,ofMul_div] at a b r ⊢
  linear_combination (norm := abel) b - a - r

theorem diagonal (x y : B) : t (x*y) (x*y) =
    t x x * t y y * (t x y / j.val x y (x*y)) ^ 2 := by
  have a := h.mul x y (x*y)
  have b := h.mul_right x x y
  have c := h.mul_right y x y
  rw [h.symm y x] at c
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  replace c := congrArg Additive.ofMul c
  simp only [map_mul,pow_two,ofMul_mul,ofMul_div] at a b c ⊢
  linear_combination (norm := abel) -a - b - c

/-- An arbitrary refinement has a character as its failure of homogeneity. -/
theorem refinement [IsAlgClosed k] :
    ∃ (q : B → kˣ) (χ : B →* kˣ),
      (∀ x y, q (x*y) = t x y / j.val x y (x*y) * (q x * q y)) ∧
      (∀ x, χ x = t x x / q x ^ 2) ∧
      (∀ x : twoTorsion B, χ x = j.val x x x / j.val 1 1 x) := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨q,hq⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric
    (fun x y => t x y / j.val x y (x*y)) h.multiplier
    (fun x y => by rw [h.symm,h.symmetric,mul_comm x y])
  have e (x y : B) := (div_eq_iff_eq_mul.mp (hq x y).symm)
  let χ : B →* kˣ := MonoidHom.mk' (fun x => t x x / q x ^ 2) (by
    intro x y
    rw [h.diagonal,e,mul_pow,mul_pow,div_mul_div_comm,mul_comm ((t x y / _) ^ 2),
      mul_div_mul_right_eq_div])
  refine ⟨q,χ,e,fun _ => rfl,fun x => ?_⟩
  have xx : x.val * x.val = 1 := (pow_two x.val).symm.trans x.property
  have a : q 1 = 1 := by
    have b := e 1 1
    rw [one_mul,h.one,div_self',one_mul] at b
    exact mul_left_cancel (show q 1 * q 1 = q 1 * 1 by rw [← b,mul_one])
  have b := e x x
  rw [xx,a,map_one,div_one] at b
  have d := h.mul x x x
  rw [xx,h.one] at d
  have r := congrArg (j.val 1 1) xx
  rw [map_mul,map_one] at r
  change t x x / q x ^ 2 = _
  apply Additive.ofMul.injective
  replace b := congrArg Additive.ofMul b
  replace d := congrArg Additive.ofMul d
  replace r := congrArg Additive.ofMul r
  simp only [pow_two,ofMul_mul,ofMul_div,ofMul_one] at b d r ⊢
  linear_combination (norm := abel) b + d + r

theorem quadratic_refinement [Finite B] [IsAlgClosed k] [CharZero k]
    (z : ∀ x : twoTorsion B, j.val x x x / j.val 1 1 x = 1) :
    ∃ q : B → kˣ, (∀ x y, q (x*y) = t x y / j.val x y (x*y) * (q x * q y)) ∧
      ∀ x, q x ^ 2 = t x x := by
  obtain ⟨q,χ,e,r,b⟩ := h.refinement
  obtain ⟨ψ,f⟩ := square_root_character χ (fun x => (b x).trans (z x))
  refine ⟨fun x => q x * ψ x,fun x y => ?_,fun x => ?_⟩
  · dsimp only
    rw [map_mul ψ,e,mul_assoc,mul_mul_mul_comm (q x)]
  · rw [mul_pow,f,r,mul_div_cancel]

end SectionPairing
namespace SelfDualExt

theorem congr (e : classes _ _ j = classes _ _ l) (x : twoTorsion B) :
    j.val x x x / j.val 1 1 x = l.val x x x / l.val 1 1 x := by
  obtain ⟨f,h⟩ := (classes_eq_iff j l).mp e
  have xx : x.val * x.val = 1 := (pow_two x.val).symm.trans x.property
  have a := DFunLike.congr_fun (h x x) x.val
  have b := DFunLike.congr_fun (h 1 1) x.val
  have c := congrArg (f x) xx
  rw [map_mul,map_one] at c
  have d := congrArg (f 1) xx
  rw [map_mul,map_one] at d
  simp only [MonoidHom.mul_apply,xx,c,d,mul_one] at a b
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  simp only [ofMul_mul,ofMul_div] at a b ⊢
  linear_combination (norm := abel) a - b

variable [IsAlgClosed k]

theorem exists_character (a : selfDualExt k B) :
    ∃ χ : twoTorsion B →* kˣ, ∀ j : scalarCocycles B (B →* kˣ),
      classes _ _ j = a.val → ∀ x : twoTorsion B, χ x = j.val x x x / j.val 1 1 x := by
  obtain ⟨j,t,h,e⟩ := a.property
  obtain ⟨_,χ,_,_,r⟩ := h.refinement
  exact ⟨χ.comp (twoTorsion B).subtype,fun l d x => (r x).trans (congr (e.trans d.symm) x)⟩

/-- Evaluate the square of a lift of x at x itself. This is independent
of the section and gives the obstruction to a Lagrangian refinement. -/
def obstruction (k B : Type u) [Field k] [CommGroup B] [IsAlgClosed k] :
    selfDualExt k B →* (twoTorsion B →* kˣ) :=
  MonoidHom.mk' (fun a => (exists_character a).choose) (by
    intro a b
    obtain ⟨j,t,h,e⟩ := a.property
    obtain ⟨l,s,g,d⟩ := b.property
    have v : classes _ _ (j*l) = (a*b).val := by rw [map_mul,e,d]; rfl
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.mul_apply,(exists_character a).choose_spec j e,
      (exists_character b).choose_spec l d,(exists_character (a*b)).choose_spec (j*l) v,
      div_mul_div_comm]
    rfl)

theorem obstruction_apply {a : selfDualExt k B} (e : classes _ _ j = a.val) (x : twoTorsion B) :
    obstruction k B a x = j.val x x x / j.val 1 1 x := (exists_character a).choose_spec j e x

end SelfDualExt
end CatLib
