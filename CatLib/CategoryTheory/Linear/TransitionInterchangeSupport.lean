/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionInterchange
public import CatLib.CategoryTheory.Linear.TransitionSupport

/-! # Naturality on extended transition matrices

Extending entries by zero off the admitted paths yields equations at
every slot. This is useful when different summands have different
multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I S T U k : Type*} [Field k] [DecidableEq I]
    {a : Transition I S} {b : Transition I T} {c : Transition I U}
    {x : Crossing k I S U} {y : Crossing k I T U} [Fintype U]

omit [DecidableEq I] in
theorem Supported.mul
    (p : Supported (a.mul c) (c.mul a) x)
    (q : Supported (b.mul c) (c.mul b) y) :
    Supported ((a.mul b).mul c) (c.mul (a.mul b)) (Crossing.mul a x y) := by
  rintro i ⟨⟨s,t⟩,u⟩ ⟨v,s',t'⟩ n
  obtain ⟨w,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  obtain ⟨f,g⟩ := mul_ne_zero_iff.mp h
  obtain ⟨α,β,e⟩ := p i (s,w) (v,s') g
  obtain ⟨γ,δ,h'⟩ := q (a.target i s) (t,u) (w,t') f
  simp only [Transition.mul,Bool.and_eq_true] at α β e γ δ h' ⊢
  rw [e] at h' δ
  exact ⟨⟨⟨α.1,γ.1⟩,γ.2⟩,⟨β.1,β.2,δ.2⟩,h'⟩

variable [Fintype S] [Fintype T] {m : Entries k I S T}

/-- A row of naturality with the support conditions absorbed by the
matrices. All three sums are over the stated slot types. -/
def Compatible (c : Transition I U) (x : Crossing k I S U) (y : Crossing k I T U)
    (m : Entries k I S T) (i : I) : Prop :=
  ∀ (s : S) (t r : U) (w : T), (∑ j, m i s j * y i (j,t) (r,w)) =
    ∑ j, x i (s,t) (r,j) * m (c.target i r) j w

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C ⥤ C} {F G H : C ⥤ C}
    {P : Frame N (post F) a} {Q : Frame N (post G) b} {R : Frame N (pre H) c}
    [F.Additive] [G.Additive] [DecidableEq U]

theorem Frame.Exchanges.extended {f : F ⟶ G}
    (p : P.Exchanges R x) (q : Q.Exchanges R y)
    (h : P.Represents Q (lift f) m) (z : ∀ i, 𝟙 (N i) ≠ 0)
    (supp : Supported a b m) (out : Supported (b.mul c) (c.mul b) y)
    (i : I) (all : ∀ r, c.valid i r = true) :
    Compatible c x y m i := by
  intro s t r w
  by_cases g : b.valid (c.target i r) w = true
  · rw [← p.naturality q h z i s t r w (by simp [Transition.mul,g,all])]
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : m i s j = 0
    · simp [e]
    rw [ite_eq_left (supp i s j e).2.2]
  trans 0
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [show y i (j,t) (r,w) = 0 from by
      by_contra u
      exact g (Bool.and_eq_true _ _ |>.mp (out i _ _ u).2.1).2,mul_zero]
  exact (Finset.sum_eq_zero (fun j _ => mul_eq_zero_of_right _
    (by by_contra u; exact g (supp _ _ _ u).2.1))).symm

end CatLib.Transition
