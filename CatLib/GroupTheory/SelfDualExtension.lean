/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:16:05 +08:00
-/
module

public import CatLib.GroupTheory.ExtensionH2
public import CatLib.GroupTheory.ScalarTwoCocycles
public import CatLib.GroupTheory.AlternatingCochain
public import CatLib.GroupTheory.CharacterCount

/-! # Self-dual abelian extensions of B by its character group -/

@[expose] public section
noncomputable section
namespace CatLib
open ExtensionH2 ScalarCocycle Multiplicative
open scoped Classical
universe u
variable {B k : Type u} [CommGroup B] [Field k]
  {j l : scalarCocycles B (B →* kˣ)} {t : B → B → kˣ}

/-- Values of a symmetric pairing on a section of the extension.
The evaluation pairing between kernel and quotient prescribes its defect. -/
structure SectionPairing (j : scalarCocycles B (B →* kˣ)) (t : B → B → kˣ) : Prop where
  symm (x y : B) : t x y = t y x
  mul (x y z : B) : t x z * t y z = j.val x y z * t (x*y) z

namespace SectionPairing
variable (h : SectionPairing j t)
include h

theorem mul_right (x y z : B) :
    t x y * t x z = j.val y z x * t x (y*z) := by
  rw [h.symm x y,h.symm x z,h.mul,h.symm (y*z)]

theorem one (x : B) : t 1 x = j.val 1 1 x := by
  have e := h.mul 1 1 x
  rw [one_mul] at e
  exact mul_right_cancel e

theorem symmetric (x y : B) : j.val x y = j.val y x := by
  apply MonoidHom.ext
  intro z
  apply mul_right_cancel (b := t (x*y) z)
  rw [← h.mul,mul_comm x y,← h.mul,mul_comm]

theorem prod {s : B → B → kˣ} (g : SectionPairing l s) : SectionPairing (j*l) (t*s) := by
  constructor
  · intro x y
    simp only [Pi.mul_apply,h.symm x y,g.symm x y]
  · intro x y z
    simp only [Subgroup.coe_mul,Pi.mul_apply,MonoidHom.mul_apply]
    rw [mul_mul_mul_comm,h.mul,g.mul,mul_mul_mul_comm]

theorem inverse : SectionPairing j⁻¹ t⁻¹ := by
  constructor
  · intro x y
    simp only [Pi.inv_apply,h.symm x y]
  · intro x y z
    simp only [Subgroup.coe_inv,Pi.inv_apply,MonoidHom.inv_apply,← mul_inv,h.mul]

end SectionPairing

/-- The fixed part of Ext, in the factor-set presentation in H². -/
def selfDualExt (k B : Type u) [Field k] [CommGroup B] : Subgroup (ScalarH2 B (B →* kˣ)) where
  carrier := {a | ∃ (j : scalarCocycles B (B →* kˣ)) (t : B → B → kˣ),
    SectionPairing j t ∧ classes _ _ j = a}
  one_mem' := ⟨1,1,⟨by intros; rfl,by intros; rfl⟩,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨j,t,h,rfl⟩ ⟨l,s,g,rfl⟩
    exact ⟨_,_,h.prod g,map_mul _ j l⟩
  inv_mem' := by
    rintro _ ⟨j,t,h,rfl⟩
    exact ⟨_,_,h.inverse,map_inv _ j⟩

namespace SectionPairing

/-- Any pairing identifying the two dual extensions can be symmetrized.
Its skew ratio descends to an alternating bicharacter of the quotient. -/
theorem symmetrize [Finite B] (a : ∀ x y z, t x z * t y z = j.val x y z * t (x*y) z)
    (b : ∀ x y z, t x y * t x z = j.val y z x * t x (y*z)) :
    ∃ s, SectionPairing j s := by
  let f x y := t x y / t y x
  have left (x y z : B) : f (x*y) z = f x z * f y z := by
    unfold f
    rw [div_mul_div_comm,a,b,mul_div_mul_left_eq_div]
  have right (x y z : B) : f x (y*z) = f x y * f x z := by
    unfold f
    rw [div_mul_div_comm,b,a,mul_div_mul_left_eq_div]
  let F : B →* B →* kˣ := MonoidHom.mk' (fun x => MonoidHom.mk' (f x) (right x))
    (fun x y => MonoidHom.ext (left x y))
  obtain ⟨u,e⟩ := AbelianThreeCocycle.alternating_commutator F
    (fun x => div_self' (t x x))
  refine ⟨fun x y => t x y * u x y,⟨?_,?_⟩⟩
  · intro x y
    exact (div_eq_div_iff_mul_eq_mul.mp (e x y)).trans (mul_comm _ _)
  · intro x y z
    rw [mul_mul_mul_comm,a,map_mul,MonoidHom.mul_apply,mul_assoc]

variable (h : SectionPairing j t)
local notation "E" => Crossed (law j)

include h in
theorem comm (x y : E) : x*y = y*x := by
  apply Crossed.ext
  · change x.left * y.left * j.val x.right y.right = y.left * x.left * j.val y.right x.right
    rw [h.symmetric,mul_comm x.left]
  · exact mul_comm x.right y.right

def pairing (x y : E) : kˣ := x.left y.right * y.left x.right * t x.right y.right

include h in
theorem pairing_symm (x y : E) : pairing (t := t) x y = pairing (t := t) y x := by
  unfold pairing
  rw [h.symm,mul_comm (x.left _)]

include h in
theorem pairing_mul (x y z : E) :
    pairing (t := t) (x*y) z = pairing (t := t) x z * pairing (t := t) y z := by
  change (x.left z.right * y.left z.right * j.val x.right y.right z.right) *
    z.left (x.right*y.right) * t (x.right*y.right) z.right = _
  unfold pairing
  rw [map_mul]
  apply Additive.ofMul.injective
  have e := congrArg Additive.ofMul (h.mul x.right y.right z.right)
  simp only [ofMul_mul] at e ⊢
  linear_combination (norm := abel) -e

include h in
theorem pairing_inl (χ : B →* kˣ) (x : E) :
    pairing (t := t) (Crossed.inl (law j) χ) x = χ x.right := by
  change χ x.right / j.val 1 1 x.right * x.left 1 * t 1 x.right = _
  rw [h.one,map_one,mul_one,div_mul_cancel]

end SectionPairing
end CatLib
