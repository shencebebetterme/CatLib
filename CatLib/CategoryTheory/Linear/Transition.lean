/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:36:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Whiskering
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-! # Paths of a linear endofunctor on a finite collection of objects

A transition specifies the endpoint of each slot. A frame consists of
the inclusion and projection maps of those slots, with zero maps in
unused positions. Consecutive frames compose by concatenating slots.
The objects themselves can be endofunctors, with postcomposition as
the action. This is the case for right tensor actions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false

variable {I S T U : Type*}

/-- The slots admitted at each label and their endpoints. -/
structure Transition (I S : Type*) where
  target : I → S → I
  valid : I → S → Bool

def Transition.mul (a : Transition I S) (b : Transition I T) : Transition I (S × T) where
  target i x := b.target (a.target i x.1) x.2
  valid i x := a.valid i x.1 && b.valid (a.target i x.1) x.2

def Transition.trivial (I : Type*) : Transition I Unit :=
  ⟨fun i _ => i,fun _ _ => true⟩

variable {C : Type*} [Category* C] [Preadditive C]
    {N : I → C} {F G H : C ⥤ C} {a : Transition I S} {b : Transition I T}
    {c : Transition I U}

/-- A family of splittings indexed by initial label and slot. -/
structure Transition.Frame (N : I → C) (F : C ⥤ C) (a : Transition I S) where
  inc : ∀ i s, N (a.target i s) ⟶ F.obj (N i)
  ret : ∀ i s, F.obj (N i) ⟶ N (a.target i s)
  exact : ∀ i s, a.valid i s = true → inc i s ≫ ret i s = 𝟙 _
  orthogonal : ∀ i s t, s ≠ t → inc i s ≫ ret i t = 0
  absent : ∀ i s, a.valid i s = false → inc i s = 0 ∧ ret i s = 0

namespace Transition.Frame

variable (P : Frame N F a) (Q : Frame N G b) (R : Frame N H c)

/-- At the empty path each object is its own sole summand. -/
def trivial (N : I → C) : Frame N (𝟭 C) (Transition.trivial I) where
  inc _ _ := 𝟙 _
  ret _ _ := 𝟙 _
  exact _ _ _ := id_comp _
  orthogonal i s t h := (h (Subsingleton.elim _ _)).elim
  absent i s h := by contradiction

/-- Concatenation of two frames. -/
def mul [G.Additive] : Frame N (F ⋙ G) (a.mul b) where
  inc i p := Q.inc (a.target i p.1) p.2 ≫ G.map (P.inc i p.1)
  ret i p := G.map (P.ret i p.1) ≫ Q.ret (a.target i p.1) p.2
  exact i p h := by
    obtain ⟨s,t⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [assoc,← assoc (G.map _),← G.map_comp,P.exact i p.1 s,G.map_id,id_comp,Q.exact _ _ t]
    rfl
  orthogonal i p q ne := by
    rcases p with ⟨s,t⟩
    rcases q with ⟨u,v⟩
    dsimp only
    rw [assoc,← assoc (G.map _),← G.map_comp]
    by_cases h : s = u
    · subst u
      have n : t ≠ v := fun z => ne (congrArg (s,·) z)
      cases hv : a.valid i s
      · rw [(P.absent i s hv).1,Limits.zero_comp,G.map_zero,Limits.zero_comp,Limits.comp_zero]
      rw [P.exact i s hv,G.map_id,id_comp,Q.orthogonal _ _ _ n]
    rw [P.orthogonal i s u h,G.map_zero,Limits.zero_comp,Limits.comp_zero]
  absent i p h := by
    rcases Bool.and_eq_false_iff.mp h with h|h
    · obtain ⟨x,y⟩ := P.absent _ _ h
      simp [x,y]
    obtain ⟨x,y⟩ := Q.absent _ _ h
    simp [x,y]

def Complete [Fintype S] : Prop :=
  ∀ i, ∑ s, P.ret i s ≫ P.inc i s = 𝟙 _

theorem Complete.mul [G.Additive] [Fintype S] [Fintype T]
    (p : P.Complete) (q : Q.Complete) : (P.mul Q).Complete := by
  intro i
  unfold Complete at p q
  rw [Fintype.sum_prod_type]
  simp only [Frame.mul,assoc,← Preadditive.comp_sum]
  simp_rw [← assoc (Q.ret _ _),← Preadditive.sum_comp]
  simp only [q,id_comp,← G.map_comp,← G.map_sum,p,G.map_id]
  rfl

variable [DecidableEq I]

/-- A slot evaluated from a fixed endpoint, zero at other endpoints. -/
def inclusion (i j : I) (s : S) : N j ⟶ F.obj (N i) :=
  if h : j = a.target i s then eqToHom (congrArg N h) ≫ P.inc i s else 0

@[simp] theorem inclusion_self (i : I) (s : S) :
    P.inclusion i (a.target i s) s = P.inc i s := by simp [inclusion]

theorem inclusion_zero (i j : I) (s : S) (n : j ≠ a.target i s) :
    P.inclusion i j s = 0 := dite_eq_right n

theorem inclusion_mul [G.Additive] (i j : I) (s : S) (t : T) :
    (P.mul Q).inclusion i j (s,t) =
      Q.inclusion (a.target i s) j t ≫ G.map (P.inc i s) := by
  unfold inclusion
  simp only [Transition.mul,Frame.mul]
  split <;> simp

end Transition.Frame
end CatLib
