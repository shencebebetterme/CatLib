/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:56:29 +08:00
-/
module

public import CatLib.GroupTheory.FiniteAssociators

/-! # Lifting finite-group associators and their gauges

Suppose a surjection of multiplicative coefficient groups admits a
unique lift of every prescribed n-th root, where n is the group order.
Averaging the pentagon gives an explicit primitive for the n-th power
of a cocycle. Lifting this primitive and taking roots gives a lift of
the original cocycle, even without a normalization hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib

variable {A B G : Type*} [CommGroup A] [CommGroup B] [Group G] [Fintype G]

/-- Each n-th root in the quotient lifts uniquely to an n-th root
of the prescribed element. -/
def LiftsPowerRoots (f : A →* B) (n : ℕ) : Prop :=
  ∀ (x : A) (y : B), f x = y ^ n → ∃! z : A, f z = y ∧ z ^ n = x

namespace LiftsPowerRoots
variable {f : A →* B}

theorem ext {n : ℕ} (root : LiftsPowerRoots f n) {x y : A}
    (h : f x = f y) (p : x ^ n = y ^ n) : x = y :=
  (root (y ^ n) (f y) (map_pow ..)).unique ⟨h,p⟩ ⟨rfl,rfl⟩

variable (surj : Function.Surjective f) (root : LiftsPowerRoots f (Fintype.card G))

include root surj in
/-- The lifted associator reduces to the specified cocycle on the nose. -/
theorem lift_associator {ω : G → G → G → B} (h : IsAssociatorCocycle ω) :
    ∃ η : G → G → G → A, IsAssociatorCocycle η ∧ ∀ a b c, f (η a b c) = ω a b c := by
  choose j hj using fun a b => surj ((∏ t, ω a b t)⁻¹)
  have eq (a b c) : f (associatorCoboundary j a b c) = ω a b c ^ Fintype.card G := by
    rw [h.pow_card]
    simp only [associatorCoboundary,map_div,map_mul,hj]
  choose η he pow using fun a b c => (root _ _ (eq a b c)).exists
  refine ⟨η,?_,he⟩
  intro a b c d
  apply root.ext
  · simp only [map_mul,he,h a b c d]
  · simp only [mul_pow,pow,associatorCoboundary_isCocycle j a b c d]

include root in
/-- When reductions agree, the comparing gauge can reduce to the identity. -/
theorem gauge_of_same_reduction {ω η : G → G → G → A}
    (h : IsAssociatorCocycle ω) (h' : IsAssociatorCocycle η)
    (red : ∀ a b c, f (ω a b c) = f (η a b c)) :
    ∃ j, IsAssociatorGauge ω η j ∧ ∀ a b, f (j a b) = 1 := by
  let t (a b c : G) := ω a b c / η a b c
  have ht : IsAssociatorCocycle t := by
    intro a b c d
    simp only [t,div_mul_div_comm,h a b c d,h' a b c d]
  have one (a b c) : f (t a b c) = 1 := by simp [t,red]
  have eq (a b) : f ((∏ c, t a b c)⁻¹) = 1 ^ Fintype.card G := by simp [map_prod,one]
  choose j hj pow using fun a b => (root _ _ (eq a b)).exists
  refine ⟨j,?_,hj⟩
  intro a b c
  have e : t a b c = associatorCoboundary j a b c := by
    apply root.ext
    · simp [one,associatorCoboundary,hj]
    · rw [ht.pow_card]
      simp only [associatorCoboundary,div_pow,mul_pow,pow]
  exact (div_eq_iff_eq_mul'.mp e)

include root surj in
/-- A specified gauge on the special fiber lifts to a gauge over A. -/
theorem lift_gauge {ω η : G → G → G → A}
    (h : IsAssociatorCocycle ω) (h' : IsAssociatorCocycle η) {u : G → G → B}
    (g : IsAssociatorGauge (fun a b c => f (ω a b c)) (fun a b c => f (η a b c)) u) :
    ∃ j, IsAssociatorGauge ω η j ∧ ∀ a b, f (j a b) = u a b := by
  choose v hv using fun a b => surj (u a b)
  have red (a b c) : f (ω a b c / associatorCoboundary v a b c) = f (η a b c) := by
    have eq : f (ω a b c) = f (η a b c) * associatorCoboundary u a b c := g a b c
    rw [map_div,eq]
    simp [associatorCoboundary,hv]
  obtain ⟨w,hw,one⟩ := root.gauge_of_same_reduction (h.div_coboundary v) h' red
  refine ⟨fun a b => w a b * v a b,?_,by simp [one,hv]⟩
  intro a b c
  have eq : ω a b c / associatorCoboundary v a b c =
      η a b c * associatorCoboundary w a b c := hw a b c
  rw [div_eq_iff_eq_mul.mp eq,mul_assoc]
  congr 1
  simp only [associatorCoboundary,div_mul_div_comm]
  congr 1 <;> ac_rfl

end LiftsPowerRoots
end CatLib
