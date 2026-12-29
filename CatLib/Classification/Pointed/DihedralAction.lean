/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:25 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Cocycles
public import CatLib.FusionCategory.Pointed.Braided.PrimeReduction
public import CatLib.GroupTheory.GeneralizedDihedral
public import Mathlib.GroupTheory.FixedPointFree

/-! # Equivariant inversion on cyclic quadratic groups

Fixed-point-free involutions on finite groups act by inversion, so any
marking of the quadratic group of a pointed quotient already respects
the involution. In cyclic coordinates one can test separation on the
sets of exponents, with no comparison between chosen generators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open LowRankPointed PointedBraiding AbelianThreeCocycle GeneralizedDihedral
set_option backward.isDefEq.respectTransparency false

theorem GeneralizedDihedral.free_intertwines {A H : Type*} [CommGroup A] [CommGroup H]
    [Finite H] (ρ : Two →* MulAut H) (free : ∀ g a, a ≠ 1 → ρ g a = a → g = 1)
    (e : A ≃* H) (g : Two) (a : A) :
    ρ g (e a) = e (inversion A g a) := by
  rcases GeneralizedDihedral.cases g with rfl|rfl
  · simp
  have hf : MonoidHom.FixedPointFree (ρ flip) := by
    intro x hx
    exact by_contra fun ne => flip_ne (free flip x ne hx)
  have hi : Function.Involutive (ρ flip) := by
    intro x
    rw [← MulAut.mul_apply,← map_mul,flip_sq,map_one]
    rfl
  rw [hf.coe_eq_inv_of_involutive hi]
  simp [inversion]

namespace LowRankPointed.Cyclic

variable {n : ℕ} [NeZero n] {T : Table (Cyclic n) (2*n)}

/-- Lift the isometry x ↦ x⁻¹. Its action fixes the form by the
inversion axiom of a quadratic form. -/
def inversionAction (h : T.Coherent)
    (pow : ∃ m : ℕ, ∀ a : Cyclic n, (a ^ Fintype.card Two) ^ m = a) :
    IsometricAction Two (cocycle h.form.toQuadraticForm) where
  onDegrees := inversion (Cyclic n)
  isometry g a := by
    rw [cocycle_self,cocycle_self]
    rcases GeneralizedDihedral.cases g with rfl|rfl
    · rw [map_one]; rfl
    · change h.form.q (inversion _ flip a) = h.form.q a
      simpa [inversion] using h.form.inv a
  averaging := .power pow

end LowRankPointed.Cyclic

namespace PointedBraiding.IsometricAction
variable {I A : Type*} [CommGroup A] [Fintype A] {v : I → cocycles A ℂˣ}

theorem marks_inversion.{w} {H : Type} [CommGroup H] [Fintype H]
    {c : I → cocycles H ℂˣ} (K : (i : I) → IsometricAction Two (c i))
    (inv : ∀ i, (K i).onDegrees = inversion H)
    (marked : ∀ {B : Type w} [CommGroup B] [Finite B] (Q : PreMetricForm ℂ B),
      Nat.card B = Nat.card H → ∃ i, ∃ e : H ≃* B, ∀ a, Q.q (e a) = (c i).val.2 a a) :
    MarksFreeActions.{w} K := by
  intro B _ _ ρ Q card free _
  obtain ⟨i,e,eq⟩ := marked Q card
  refine ⟨i,e,eq,?_⟩
  rw [inv]
  exact GeneralizedDihedral.free_intertwines ρ free e

omit [Fintype A] in
theorem separated_of_exponents {m : ℕ} [NeZero m] (q : I → A → ZMod m)
    (coord : ∀ i a, (v i).val.2 a a = root (q i a))
    (distinct : ∀ i j, (∀ a, ∃ b, q j b = q i a) → (∀ a, ∃ b, q i b = q j a) → i = j)
    (i j : I) (f : ∀ a, ∃ b, (v j).val.2 b b = (v i).val.2 a a)
    (g : ∀ a, ∃ b, (v i).val.2 b b = (v j).val.2 a a) : i = j := by
  apply distinct
  · intro a
    obtain ⟨b,h⟩ := f a
    rw [coord,coord] at h
    exact ⟨b,root_injective h⟩
  · intro a
    obtain ⟨b,h⟩ := g a
    rw [coord,coord] at h
    exact ⟨b,root_injective h⟩

end PointedBraiding.IsometricAction
end CatLib
