/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:38:10 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Transition
public import Mathlib.Algebra.Module.BigOperators

/-! # Matrices of natural transformations in transition frames

An entry describes the action on a chosen summand. Precomposition keeps
the initial slot unchanged and postcomposition keeps the final one.
These rules apply without a simplicity hypothesis on the labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I S T U k : Type*} [Field k]
    {a : Transition I S} {b : Transition I T} {c : Transition I U}

abbrev Entries (k I S T : Type*) := I → S → T → k

def Entries.comp [Fintype T] (m : Entries k I S T) (n : Entries k I T U) :
    Entries k I S U := fun i s u => ∑ t, m i s t * n i t u

def Entries.left [DecidableEq U] (c : Transition I U) (m : Entries k I S T) :
    Entries k I (U × S) (U × T) :=
  fun i p q => if p.1 = q.1 then m (c.target i p.1) p.2 q.2 else 0

def Entries.right [DecidableEq U] [DecidableEq I] (a : Transition I S) (b : Transition I T)
    (m : Entries k I S T) : Entries k I (S × U) (T × U) :=
  fun i p q =>
    if p.2 = q.2 ∧ a.target i p.1 = b.target i q.1 then m i p.1 q.1 else 0

namespace Frame

variable [DecidableEq I] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C} {F G H : C ⥤ C}
    {P : Frame N F a} {Q : Frame N G b} {R : Frame N H c}

/-- Unused target slots have zero inclusion, so their coefficients may
be ignored. The endpoint is kept explicit for composition. -/
def Represents [Fintype T] (P : Frame N F a) (Q : Frame N G b)
    (f : F ⟶ G) (m : Entries k I S T) : Prop :=
  ∀ i j s, P.inclusion i j s ≫ f.app (N i) = ∑ t, m i s t • Q.inclusion i j t

namespace Represents

variable [Fintype T] {m : Entries k I S T} {f : F ⟶ G}

theorem comp [Fintype U] {n : Entries k I T U} {g : G ⟶ H}
    (p : P.Represents Q f m) (q : Q.Represents R g n) :
    P.Represents R (f ≫ g) (Entries.comp m n) := by
  intro i j s
  rw [NatTrans.comp_app,← assoc,p i j s,Preadditive.sum_comp]
  simp_rw [Linear.smul_comp,q i j,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [Entries.comp,Finset.sum_smul]

theorem smul (p : P.Represents Q f m) (r : k) :
    P.Represents Q (r • f) (fun i s t => r * m i s t) := by
  intro i j s
  change _ ≫ (r • f.app (N i)) = _
  rw [Linear.comp_smul,p i j s,Finset.smul_sum]
  simp only [smul_smul]

theorem add {n : Entries k I S T} {g : F ⟶ G} (p : P.Represents Q f m)
    (q : P.Represents Q g n) :
    P.Represents Q (f + g) (fun i s t => m i s t + n i s t) := by
  intro i j s
  change _ ≫ (f.app (N i) + g.app (N i)) = _
  rw [Preadditive.comp_add,p i j s,q i j s]
  simp only [add_smul,Finset.sum_add_distrib]

theorem left [Fintype U] [DecidableEq U] [F.Additive] [G.Additive]
    (p : P.Represents Q f m) (R : Frame N H c) :
    (R.mul P).Represents (R.mul Q) (Functor.whiskerLeft H f) (Entries.left c m) := by
  rintro i j ⟨u,s⟩
  rw [inclusion_mul,Functor.whiskerLeft_app,assoc,f.naturality,← assoc,p,
    Preadditive.sum_comp,Fintype.sum_prod_type,Finset.sum_eq_single u]
  · simp only [Entries.left,ite_true,inclusion_mul,Linear.smul_comp]
  · intro v _ ne
    simp [Entries.left,Ne.symm ne]
  simp

theorem right [Fintype U] [DecidableEq U] [H.Additive] [H.Linear k]
    (p : P.Represents Q f m) (R : Frame N H c) :
    (P.mul R).Represents (Q.mul R) (Functor.whiskerRight f H) (Entries.right a b m) := by
  rintro i j ⟨s,u⟩
  have p₀ := p i (a.target i s) s
  rw [inclusion_self] at p₀
  rw [inclusion_mul,Functor.whiskerRight_app,assoc,← H.map_comp,p₀,H.map_sum,
    Preadditive.comp_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single u]
  · by_cases e : a.target i s = b.target i t
    · have eq := congrArg (fun x => R.inclusion x j u ≫ H.map (Q.inclusion i x t)) e
      rw [inclusion_self] at eq
      simp only [inclusion_mul,Entries.right,e,and_self,ite_true,
        Functor.map_smul,Linear.comp_smul,eq]
    simp [inclusion_zero Q i _ t e,Entries.right,e]
  · intro v _ ne
    simp [Entries.right,Ne.symm ne]
  simp

end Represents
end Frame
end CatLib.Transition
