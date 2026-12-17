/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:54:44 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology
public import CatLib.GroupTheory.AlternatingCochain

/-! # Alternation of a third group cohomology class -/

@[expose] public section
noncomputable section
namespace CatLib
open groupCohomology CategoryTheory
universe u
variable {G A : Type u} [CommGroup G] [CommGroup A] {ω η : G → G → G → A}

def IsSoft {G A : Type*} [Group G] [CommGroup A] (α : G → G → G → A) : Prop :=
  ∀ z, ∃ c : G → A, ∀ x y, c x * c y = doubleTheta α z x y * c (x*y)

/-- Alternating trilinear maps, in multiplicative notation. -/
def alternatingForms (G A : Type*) [CommGroup G] [CommGroup A] :
    Subgroup (G →* G →* G →* A) where
  carrier := {b | (∀ x, b x x = 1) ∧ ∀ x y z, b x y z = b y z x}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro b c ⟨hb,tb⟩ ⟨hc,tc⟩
    exact ⟨by simp [hb,hc],fun x y z => congrArg₂ (· * ·) (tb x y z) (tc x y z)⟩
  inv_mem' := by
    rintro b ⟨hb,tb⟩
    exact ⟨by simp [hb],fun x y z => congrArg Inv.inv (tb x y z)⟩

def alt₃ (ω : G → G → G → A) (x y z : G) :=
  doubleTheta ω z x y / doubleTheta ω z y x

private theorem conj_id (x z : G) : rightConjugation x z = z :=
  rightConjugation_of_commute (mul_comm z x)

theorem alt₃_formula (ω : G → G → G → A) (x y z : G) :
    alt₃ ω x y z = (ω x y z * ω y z x * ω z x y) / (ω x z y * ω z y x * ω y x z) := by
  apply Additive.ofMul.injective
  simp only [alt₃,doubleTheta,conj_id,ofMul_div,ofMul_mul]
  abel

theorem alt₃_cyclic (ω : G → G → G → A) (x y z : G) :
    alt₃ ω x y z = alt₃ ω y z x := by
  rw [alt₃_formula,alt₃_formula]
  congr 1 <;> ac_rfl

namespace IsAssociatorCocycle
variable (h : IsAssociatorCocycle ω)
include h

theorem alt_mul (x y z w : G) : alt₃ ω x y (z*w) = alt₃ ω x y z * alt₃ ω x y w := by
  have a := doubleTheta_conjugationCochain h z w x y
  have b := doubleTheta_conjugationCochain h z w y x
  simp only [conj_id,mul_comm y x] at a b
  apply Additive.ofMul.injective
  replace a := congrArg Additive.ofMul a
  replace b := congrArg Additive.ofMul b
  simp only [alt₃,ofMul_mul,ofMul_div] at a b ⊢
  linear_combination (norm := abel) b - a

/-- The alternation is trivial precisely for soft twists over divisible coefficients. -/
theorem soft_iff [RootableBy A ℕ] : IsSoft ω ↔ ∀ x y z, alt₃ ω x y z = 1 := by
  constructor
  · intro s x y z
    obtain ⟨c,t⟩ := s z
    rw [alt₃,div_eq_one]
    exact mul_right_cancel (show doubleTheta ω z x y * c (x*y) = doubleTheta ω z y x * c (x*y) by
      rw [← t,mul_comm x y,← t,mul_comm])
  · intro t z
    have assoc (x y w : G) := doubleTheta_cocycle h z x y w
    simp only [conj_id] at assoc
    obtain ⟨f,hf⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric (doubleTheta ω z)
      assoc (fun x y => div_eq_one.mp (t x y z))
    refine ⟨fun x => (f x)⁻¹,fun x y => ?_⟩
    rw [hf,← mul_inv,div_eq_mul_inv,mul_right_comm,mul_inv_cancel,one_mul]

omit h in
def alternating (h : IsAssociatorCocycle ω) : alternatingForms G A := by
  let u x y := MonoidHom.mk' (alt₃ ω x y) (h.alt_mul x y)
  let v x := MonoidHom.mk' (u x) (fun y z => MonoidHom.ext fun w => by
    change alt₃ ω x (y*z) w = alt₃ ω x y w * alt₃ ω x z w
    rw [alt₃_cyclic,alt₃_cyclic ω (y*z),h.alt_mul,alt₃_cyclic ω w x y,alt₃_cyclic ω w x z])
  let b := MonoidHom.mk' v (fun x y => MonoidHom.ext fun z => MonoidHom.ext fun w => by
    change alt₃ ω (x*y) z w = alt₃ ω x z w * alt₃ ω y z w
    rw [alt₃_cyclic,h.alt_mul,alt₃_cyclic ω x z w,alt₃_cyclic ω y z w])
  exact ⟨b,fun x => MonoidHom.ext fun z => div_self' (doubleTheta ω z x x),alt₃_cyclic ω⟩

theorem alternating_apply (x y z : G) : h.alternating.val x y z = alt₃ ω x y z := rfl

theorem alternating_congr (g : IsAssociatorCocycle η)
    (e : h.cohomologyClass = g.cohomologyClass) : h.alternating = g.alternating := by
  obtain ⟨j,t⟩ := (h.cohomologyClass_eq_iff g).mp e
  refine Subtype.ext (MonoidHom.ext fun x => MonoidHom.ext fun y => MonoidHom.ext fun z => ?_)
  rw [alternating_apply,alternating_apply,alt₃_formula,alt₃_formula]
  apply Additive.ofMul.injective
  unfold IsAssociatorGauge at t
  simp only [t,associatorCoboundary,ofMul_mul,ofMul_div,mul_comm y x,mul_comm z x,mul_comm z y]
  abel

end IsAssociatorCocycle
end CatLib
