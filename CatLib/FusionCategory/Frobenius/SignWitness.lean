/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:44:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EndpointSigns

/-! # Existence of compatible orientations by a change of basis -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open Matrix
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Signs
variable {A B D E : Signs}

def count {α β : Type} (m : Matrix α β ℕ) : Matrix α β ℂ := m.map Nat.cast

/-- In the new basis the diagram has natural coefficients and the
all-zero entry is positive. The original basis records actual signs. -/
def Witness (A B : Signs) (R : A.ι → B.ι → Prop) : Prop :=
  ∃ (u : Matrix A.ι B.ι ℂ) (v : Matrix A.ι B.ι ℕ),
    (∀ x y, u x y ≠ 0 → R x y) ∧ 0 < v A.zero B.zero ∧ u * B.H = A.H * count v

namespace Witness
variable {R : A.ι → B.ι → Prop}

theorem mono {S : A.ι → B.ι → Prop} (h : Witness A B R)
    (f : ∀ x y, R x y → S x y) : Witness A B S := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  exact ⟨u,v,fun x y hy => f x y (hu x y hy),hv,e⟩

theorem comp {S : B.ι → D.ι → Prop} (h : Witness A B R) (l : Witness B D S) :
    Witness A D (fun x z => ∃ y, R x y ∧ S y z) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  obtain ⟨a,b,ha,hb,d⟩ := l
  refine ⟨u*a,v*b,?_,?_,?_⟩
  · intro x z hz
    rw [Matrix.mul_apply] at hz
    obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact ⟨y,hu _ _ (left_ne_zero_of_mul hy),ha _ _ (right_ne_zero_of_mul hy)⟩
  · rw [Matrix.mul_apply]
    exact (Nat.mul_pos hv hb).trans_le
      (Finset.single_le_sum (f := fun y => v A.zero y * b y D.zero)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · have hvb : count (v*b) = count v * count b := by
      ext
      simp [count,Matrix.mul_apply]
    rw [Matrix.mul_assoc,d,← Matrix.mul_assoc,e,Matrix.mul_assoc,hvb]

theorem tensor {S : D.ι → E.ι → Prop} (h : Witness A B R) (l : Witness D E S) :
    Witness (A.pair D) (B.pair E)
      (fun x y => R x.1 y.1 ∧ S x.2 y.2) := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  obtain ⟨a,b,ha,hb,d⟩ := l
  refine ⟨u ⊗ₖ a,v ⊗ₖ b,?_,Nat.mul_pos hv hb,?_⟩
  · intro x y hy
    change u x.1 y.1 * a x.2 y.2 ≠ 0 at hy
    exact ⟨hu _ _ (left_ne_zero_of_mul hy),ha _ _ (right_ne_zero_of_mul hy)⟩
  · have hvb : count (v ⊗ₖ b) = count v ⊗ₖ count b := by
      ext
      simp [count]
    change (u ⊗ₖ a) * (B.H ⊗ₖ E.H) = (A.H ⊗ₖ D.H) * count (v ⊗ₖ b)
    rw [← mul_kronecker_mul,e,d,mul_kronecker_mul,hvb]

theorem closed {S : empty.ι → empty.ι → Prop} (h : Witness empty empty S) :
    S empty.zero empty.zero := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  apply hu
  have h0 := congrArg (fun M => M empty.zero empty.zero) e
  simp [Matrix.mul_apply,empty,count] at h0
  erw [h0]
  exact Nat.cast_ne_zero.mpr hv.ne'

end Witness
end Signs

end CatLib.Frobenius.Alexander
