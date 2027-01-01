/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:27:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TestLines.ParallelLines

/-! # Excluding multiple collisions at every finite place
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Polynomial
variable {k E J : Type} [Field k] [Field E] [Finite J]
    {H D : k[X]} {P : Ideal k[X]} {u : J → k[X]}

variable {n : ℕ} {f g : Fin n → k[X]} {z : Fin n → k}
    {a b : Option (Edge n)} {i j : Fin n}

def SimpleCollisions (v : Fin n → E) : Prop :=
  ∀ e : Edge n, v e.val.1 = v e.val.2 → (∑ i, v i) ≠ 0 ∧
    ∀ d : Edge n, v d.val.1 = v d.val.2 →
      (d.val.1 = e.val.1 ∧ d.val.2 = e.val.2) ∨ (d.val.1 = e.val.2 ∧ d.val.2 = e.val.1)

/-- The finite tests apply over any residue field. At infinity the slope
separates all labels and the sum has the same pole order. -/
structure Clean (f : Fin n → k[X]) : Prop where
  finite : ∀ {E : Type} [Field E] (r : k[X] →+* E), SimpleCollisions (r ∘ f)
  infinity : ∃ (g : Fin n → k[X]) (z : Fin n → k) (P : k[X]), GoodSlope z ∧
    0 < P.natDegree ∧ (∀ i, (g i).natDegree < P.natDegree) ∧ f = translate g z P

def Safe (H : k[X]) (f : Fin n → k[X]) : Prop :=
  ∀ {E : Type} [Field E] (r : k[X] →+* E), r H = 0 → Injective (r ∘ f)

theorem Safe.congr (t : Safe H f) (e : ∀ i, H ∣ g i - f i) : Safe H g := by
  intro E _ r h
  have u : r ∘ g = r ∘ f := by
    funext i
    exact sub_eq_zero.mp ((map_sub r _ _).symm.trans (mapped_zero r (e i) h))
  rw [u]
  exact t _ h

theorem clean [Finite k] (size : 3 ≤ n)
    (large : Nat.card (Option (Edge n)) < Nat.card k)
    (h : GoodSlope z) (nz : H ≠ 0) (t : Safe H f) :
    ∃ v : Fin n → k[X], Clean v ∧ ∀ i, H ∣ v i - f i := by
  obtain ⟨g,s,d⟩ := separate nz f
  obtain ⟨b,l⟩ := long_enough g
  obtain ⟨P,m,r,u⟩ := avoiding large nz (intercept g z) b
  let v := translate g z P
  have eq (i) : H ∣ v i - f i := by
    rw [show v i = g i + C (z i)*P from rfl,add_sub_right_comm]
    exact dvd_add (d i) (dvd_mul_of_dvd_right m _)
  refine ⟨v,⟨?_,g,z,P,h,Nat.zero_le _ |>.trans_lt r,fun i => (l i).trans r,rfl⟩,eq⟩
  intro E _ w e a
  have guard : w H ≠ 0 := fun p => e.2 ((t.congr eq w p) a)
  have b := intercept_zero (f := g) (P := P) (a := some e) h w (sub_eq_zero.mpr a)
  refine ⟨fun p => s.sum_diff size h e
    (u w guard none (some e) (intercept_zero h w p) b),fun q c => ?_⟩
  exact s.edges h (u w guard _ _ (intercept_zero h w (sub_eq_zero.mpr c)) b)

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal.Line
