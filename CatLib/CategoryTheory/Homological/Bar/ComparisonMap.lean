/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:47:16 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ProjectiveClass
public import Mathlib.Algebra.Homology.Opposite

/-! # The comparison theorem for projective classes

GHS Theorem 2.13. Only the source needs projective terms and only the
target needs to pass the exactness test. We construct maps and homotopies
on the unaugmented complexes, keeping the equation at the augmentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] {T : Comonad C}
  {P Q : Augmented C}

/-- Drop the augmentation object and put the first term in degree zero. -/
abbrev chains (P : Augmented C) : ChainComplex C ℕ :=
  ChainComplex.of (fun n => P.obj (n+1)) (fun n => P.d (n+1)) (fun n => P.square (n+1))

@[simp] theorem chains_d (n : ℕ) : P.chains.d (n+1) n = P.d (n+1) :=
  ChainComplex.of_d (fun i => P.obj (i+1)) (fun i => P.d (i+1)) n

theorem chains_comm (u : P.chains ⟶ Q.chains) (n : ℕ) :
    u.f (n+1) ≫ Q.d (n+1) = P.d (n+1) ≫ u.f n := by
  rw [← chains_d, ← chains_d, u.comm]

/-- Existence of a compatible sequence of choices, propagating an invariant. -/
private theorem propagate {A : ℕ → Type*} (I : ∀ n, A n → Prop)
    (R : ∀ n, A n → A (n+1) → Prop) (x : A 0) (h : I 0 x)
    (step : ∀ n y, I n y → ∃ z, I (n+1) z ∧ R n y z) :
    ∃ s : ∀ n, A n, s 0 = x ∧ ∀ n, R n (s n) (s (n+1)) := by
  let s : ∀ n, {y // I n y} := Nat.rec ⟨x, h⟩
    (fun n y => ⟨(step n y.1 y.2).choose, (step n y.1 y.2).choose_spec.1⟩)
  exact ⟨fun n => (s n).1, rfl, fun n => (step n _ (s n).2).choose_spec.2⟩

namespace ExactFor
variable (h : Q.ExactFor T)
  (p : ∀ n, IsSplitEpi (T.ε.app (P.obj (n+1))))
include h

theorem liftFirst {X : C} (hx : IsSplitEpi (T.ε.app X)) (b : X ⟶ Q.obj 0) :
    ∃ x, x ≫ Q.d 0 = b := by
  obtain ⟨x, e⟩ := h.first X (T.ε.app X ≫ b)
  exact ⟨section_ (T.ε.app X) ≫ x, by rw [assoc, e, IsSplitEpi.id_assoc]⟩

theorem liftNext {X : C} (hx : IsSplitEpi (T.ε.app X)) (n : ℕ) (b : X ⟶ Q.obj (n+1))
    (hb : b ≫ Q.d n = 0) : ∃ x, x ≫ Q.d (n+1) = b := by
  obtain ⟨x, e⟩ := h.exact n X (T.ε.app X ≫ b) (by rw [assoc, hb, comp_zero])
  change x ≫ Q.d (n+1) = _ at e
  exact ⟨section_ (T.ε.app X) ≫ x, by rw [assoc, e, IsSplitEpi.id_assoc]⟩

include p
/-- Every morphism of augmentation objects admits a comparison map. -/
theorem exists_map (f : P.obj 0 ⟶ Q.obj 0) :
    ∃ u : P.chains ⟶ Q.chains, u.f 0 ≫ Q.d 0 = P.d 0 ≫ f := by
  obtain ⟨x, hx⟩ := h.liftFirst (p 0) (P.d 0 ≫ f)
  let I := fun n (y : P.obj (n+1) ⟶ Q.obj (n+1)) => P.d (n+1) ≫ y ≫ Q.d n = 0
  let R := fun n (y : P.obj (n+1) ⟶ Q.obj (n+1)) (z : P.obj (n+2) ⟶ Q.obj (n+2)) =>
    z ≫ Q.d (n+1) = P.d (n+1) ≫ y
  have step : ∀ n y, I n y → ∃ z, I (n+1) z ∧ R n y z := by
    intro n y hy
    obtain ⟨z, hz⟩ := h.liftNext (p (n+1)) n (P.d (n+1) ≫ y) (by rw [assoc]; exact hy)
    exact ⟨z, by dsimp [I]; rw [hz, ← assoc, P.square, zero_comp], hz⟩
  obtain ⟨s, hs, e⟩ := propagate I R x (by dsimp [I]; rw [hx, ← assoc, P.square, zero_comp]) step
  refine ⟨ChainComplex.ofHom s (fun n => by rw [chains_d, chains_d]; exact e n), ?_⟩
  exact (congrArg (· ≫ Q.d 0) hs).trans hx

omit h p in
private def homotopyOf (w : P.chains ⟶ Q.chains)
    (s : ∀ n, P.obj n ⟶ Q.obj (n+1)) (h₀ : s 0 = 0)
    (e : ∀ n, s (n+1) ≫ Q.d (n+1) = w.f n - P.d n ≫ s n) :
    Homotopy w 0 := by
  let t : ∀ i j, (ComplexShape.down ℕ).Rel j i → (P.chains.X i ⟶ Q.chains.X j) := by
    intro i j hij
    change i+1 = j at hij
    subst j
    exact s (i+1)
  have he : w = Homotopy.nullHomotopicMap' (C := P.chains) (D := Q.chains) t := by
    ext n
    cases n with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left
        (k₁ := 1) (by rfl) (by simp), chains_d]
      exact (show s 1 ≫ Q.d 1 = w.f 0 by rw [e, h₀, comp_zero, sub_zero]).symm
    | succ n =>
      rw [Homotopy.nullHomotopicMap'_f (k₂ := n+2) (k₀ := n) (by rfl) (by rfl),
        chains_d, chains_d]
      change w.f (n+1) = P.d (n+1) ≫ s (n+1) + s (n+2) ≫ Q.d (n+2)
      rw [e, add_sub_cancel]
  rw [he]
  exact Homotopy.nullHomotopy' t

/-- GHS Theorem 2.13, uniqueness up to homotopy. The comparison is
relative to the specified map of the augmentation objects. -/
theorem homotopic {u v : P.chains ⟶ Q.chains}
    (huv : u.f 0 ≫ Q.d 0 = v.f 0 ≫ Q.d 0) : Nonempty (Homotopy u v) := by
  let w := u - v
  have hw : w.f 0 ≫ Q.d 0 = 0 := by
    rw [show w.f 0 = u.f 0 - v.f 0 from rfl, Preadditive.sub_comp, huv, sub_self]
  let I := fun n (x : P.obj n ⟶ Q.obj (n+1)) => (w.f n - P.d n ≫ x) ≫ Q.d n = 0
  let R := fun n (x : P.obj n ⟶ Q.obj (n+1)) (y : P.obj (n+1) ⟶ Q.obj (n+2)) =>
    y ≫ Q.d (n+1) = w.f n - P.d n ≫ x
  have step : ∀ n x, I n x → ∃ y, I (n+1) y ∧ R n x y := by
    intro n x hx
    obtain ⟨y, hy⟩ := h.liftNext (p n) n _ hx
    refine ⟨y, ?_, hy⟩
    dsimp only [I]
    rw [Preadditive.sub_comp, assoc, chains_comm, hy, Preadditive.comp_sub,
      ← assoc, P.square, zero_comp, sub_zero, sub_self]
  have h₀ : I 0 0 := by dsimp only [I]; rw [comp_zero, sub_zero, hw]
  let e := propagate I R 0 h₀ step
  exact ⟨Homotopy.equivSubZero.symm
    (homotopyOf w e.choose e.choose_spec.1 e.choose_spec.2)⟩

end ExactFor
end CatLib.Augmented
