/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:31:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.SampleModulus
public import CatLib.FusionCategory.Frobenius.OrderedPoints

/-! # Polynomial test curves through prescribed Frobenius classes
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
open CatLib.Frobenius.External.Companion.Affine ColoredCoordinates ColoredCoordinates.RootFrame

variable {k A : Type} [Group A] [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {ι : Type*} {n : ℕ} {w : Fin n → ι}

theorem clean_points (C : Classes (orderedDivisor w k) p A)
    (size : 3 ≤ n) (big : n < p) (large : Nat.card (Option (Edge n)) < Nat.card k)
    (S : Finset ℕ) (b : ℕ → A) (ne : S.Nonempty)
    (h : ∀ d ∈ S, 0 < d ∧ b d ∈ C.values d) :
    ∃ f : Fin n → k[X], Clean f ∧ MvPolynomial.aeval f (orderedDivisor w k) ≠ 0 ∧
      ∀ d ∈ S, ∃ (hd : 0 < d) (P : PowerBasis k (Ext k p ⟨d,hd⟩))
        (x : Affine.Point (orderedDivisor w k) p ⟨d,hd⟩),
        C.frob _ x = b d ∧ ∀ j, aeval P.gen (f j) = x.val j := by
  have : Nonempty S := ne.to_subtype
  let d (i : S) : ℕ+ := ⟨i,(h i i.property).1⟩
  let P (i : S) := Field.powerBasisOfFiniteOfSeparable k (Ext k p (d i))
  have deg (i : S) : (P i).dim = i.val := dim _
  have inj : Injective fun i => (P i).dim :=
    fun i j e => Subtype.ext ((deg i).symm.trans (e.trans (deg j)))
  choose x hx using fun i : S => (C.mem (d i).pos).mp (h i i.property).2
  obtain ⟨z,s⟩ := slope (k := k) (by omega) big
  obtain ⟨f,good,ev⟩ := clean_interpolate P inj (fun i => (x i).val)
    (fun i => (distinct_ordered w _).mp (x i).property) size large s
  refine ⟨f,good,?_,fun i hi => ⟨(h i hi).1,P ⟨i,hi⟩,x ⟨i,hi⟩,hx ⟨i,hi⟩,ev ⟨i,hi⟩⟩⟩
  intro eq
  let i := Classical.arbitrary S
  have u := pullback_value (P i).gen (x := (x i).val) (f := f) (ev i) (orderedDivisor w k)
  rw [eq,map_zero] at u
  exact (x i).property u.symm

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
