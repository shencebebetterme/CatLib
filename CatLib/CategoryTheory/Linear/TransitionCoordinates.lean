/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransitionMatrix
import Mathlib.Algebra.Module.Torsion.Field

/-! # Reading and comparing transition matrices -/

@[expose] public section
noncomputable section
namespace CatLib.Transition.Frame
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I S T U k : Type*} [Field k] [DecidableEq I]
    {a : Transition I S} {b : Transition I T} {c : Transition I U}
    {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C} {F G H : C ⥤ C}
    {P : Frame N F a} {Q : Frame N G b} {R : Frame N H c}

omit [DecidableEq I] in
/-- Inclusions of a complete frame are jointly epimorphic. -/
theorem Complete.ext [Fintype S] (p : P.Complete) (i : I) {Z : C} {u v : F.obj (N i) ⟶ Z}
    (h : ∀ s, P.inc i s ≫ u = P.inc i s ≫ v) : u = v := by
  have e := p i
  calc
    u = (∑ s, P.ret i s ≫ P.inc i s) ≫ u := by rw [e,id_comp]
    _ = (∑ s, P.ret i s ≫ P.inc i s) ≫ v := by simp only [Preadditive.sum_comp,assoc,h]
    _ = v := by rw [e,id_comp]

theorem inclusion_ret (P : Frame N F a) (i j : I) {s t : S} (n : s ≠ t) :
    P.inclusion i j s ≫ P.ret i t = 0 := by
  unfold inclusion
  split
  · rw [assoc,P.orthogonal i s t n,Limits.comp_zero]
  exact Limits.zero_comp

theorem from_slot [Fintype T] (Q : Frame N G b) (i : I) (t : T)
    (v : b.valid i t = true) (r : T → k) :
    (∑ x, r x • Q.inclusion i (b.target i t) x) ≫ Q.ret i t = r t • 𝟙 _ := by
  rw [Preadditive.sum_comp,Finset.sum_eq_single t]
  · rw [Linear.smul_comp,inclusion_self,Q.exact i t v]
  · intro s _ n
    rw [Linear.smul_comp,inclusion_ret _ _ _ n,smul_zero]
  simp

variable [Fintype T] {m : Entries k I S T} {f : F ⟶ G}

/-- It suffices to check the coefficients only at the endpoint of each
source slot, when the proposed matrix preserves endpoints. -/
theorem represents_of_target
    (supported : ∀ i s t, m i s t ≠ 0 → a.target i s = b.target i t)
    (h : ∀ i s, P.inc i s ≫ f.app (N i) =
      ∑ t, m i s t • Q.inclusion i (a.target i s) t) : P.Represents Q f m := by
  intro i j s
  by_cases e : j = a.target i s
  · subst j
    rw [inclusion_self,h]
  rw [P.inclusion_zero i j s e,Limits.zero_comp]
  symm
  apply Finset.sum_eq_zero
  intro t _
  by_cases n : m i s t = 0
  · rw [n,zero_smul]
  rw [Q.inclusion_zero _ _ _ (fun u => e (u.trans (supported i s t n).symm)),smul_zero]

namespace Represents

theorem read (p : P.Represents Q f m) (i : I) (s : S) (t : T) (v : b.valid i t = true) :
    P.inclusion i (b.target i t) s ≫ f.app (N i) ≫ Q.ret i t = m i s t • 𝟙 _ := by
  rw [← assoc,p i _ s,Q.from_slot i t v]

/-- Equality of represented transformations forces agreement at
every admitted target slot, including all multiplicity indices. -/
theorem compare {n : Entries k I S T} {g : F ⟶ G}
    (p : P.Represents Q f m) (q : P.Represents Q g n) (e : f = g)
    (nz : ∀ i, 𝟙 (N i) ≠ 0) (i : I) (s : S) (t : T) (v : b.valid i t = true) :
    m i s t = n i s t := by
  subst g
  apply smul_left_injective k (nz (b.target i t))
  exact (p.read i s t v).symm.trans (q.read i s t v)

theorem app_eq [Fintype S] {g : F ⟶ G} (p : P.Represents Q f m) (q : P.Represents Q g m)
    (s : P.Complete) (i : I) : f.app (N i) = g.app (N i) := by
  apply s.ext i
  intro t
  rw [← inclusion_self P i t,p i _ t,q i _ t]

theorem changeSlots {V W : Type*} {d : Transition I V} {e : Transition I W}
    [Fintype W] {A : Frame N F d} {B : Frame N G e}
    (p : P.Represents Q f m) (u : V → S) (v : W ≃ T)
    (h : ∀ i j x, A.inclusion i j x = P.inclusion i j (u x))
    (g : ∀ i j y, B.inclusion i j y = Q.inclusion i j (v y)) :
    A.Represents B f (fun i x y => m i (u x) (v y)) := by
  intro i j x
  rw [h,p i j,← Equiv.sum_comp v]
  exact Finset.sum_congr rfl fun y _ => by rw [g]

end Represents
end CatLib.Transition.Frame
