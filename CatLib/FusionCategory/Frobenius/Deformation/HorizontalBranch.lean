/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:33:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.CompletionSurjections
public import Mathlib.RingTheory.Ideal.GoingDown

/-! # Horizontal components with an assigned lower bound on height
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000


variable {A B : Type*} [CommRing A] [CommRing B]

theorem strict_mod {P Q U : Ideal B} (u : P ≤ Q) (v : Q < U) :
    Q.map (Ideal.Quotient.mk P) < U.map (Ideal.Quotient.mk P) := by
  refine lt_of_le_not_ge (Ideal.map_mono v.le) fun w => v.not_ge ?_
  have t := Ideal.map_le_iff_le_comap.mp w
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at t
  change U ≤ Q ⊔ RingHom.ker (Ideal.Quotient.mk P) at t
  rwa [Ideal.mk_ker,sup_eq_left.mpr u] at t

theorem horizontal [IsDomain A] [Algebra A B] [Algebra.HasGoingDown A B]
    {p : Ideal A} [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    {n : ℕ} (h : n ≤ p.height) :
    ∃ (P : Ideal B) (_ : P.IsPrime), P.LiesOver (⊥ : Ideal A) ∧ P ≤ Q ∧
      n ≤ (Q.map (Ideal.Quotient.mk P)).height := by
  induction n generalizing p Q with
  | zero =>
    obtain ⟨P,le,hP,over⟩ := Ideal.exists_ideal_le_liesOver_of_le Q
      (show (⊥ : Ideal A) ≤ p from bot_le)
    exact ⟨P,hP,over,le,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ,ENat.add_one_le_iff (ENat.natCast_ne_top n),← not_le,
      Ideal.height_le_iff] at h
    push Not at h
    obtain ⟨q,hq,lt,d⟩ := h
    obtain ⟨U,u,hU,v⟩ := Ideal.exists_ideal_lt_liesOver_of_lt Q lt
    obtain ⟨P,hP,w,t,r⟩ := ih U d
    have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (show RingHom.ker _ ≤ U from by rwa [Ideal.mk_ker])
    have := Ideal.map_isPrime_of_surjective (f := Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (show RingHom.ker _ ≤ Q from by
        rw [Ideal.mk_ker]; exact t.trans u.le)
    refine ⟨P,hP,w,t.trans u.le,?_⟩
    rw [Nat.cast_succ]
    exact (add_le_add_left r 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime (strict_mod t u))

end CatLib.Frobenius.Deformation
