/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:38:58 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.BoundedPath
public import CatLib.Modular.WZW.E8Pair

/-! # The E₈ fundamental vector at the vertical node

Deleting the vertical node leaves an A₇ chain. The adjoint highest
vector and the first fundamental vector generate opposite strings
of eight weights along this chain. Their quantum contraction has
degree one on the deleted node and zero on the chain.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.E8Adjoint
open DynkinType
open QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private def horizontal : Fin 7 → Fin 8 := ![0,2,3,4,5,6,7]

private def leftWeight : Fin 8 → Fin 8 → ℤ :=
  ![![1,0,0,0,0,0,0,0],
    ![-1,0,1,0,0,0,0,0],
    ![0,0,-1,1,0,0,0,0],
    ![0,1,0,-1,1,0,0,0],
    ![0,1,0,0,-1,1,0,0],
    ![0,1,0,0,0,-1,1,0],
    ![0,1,0,0,0,0,-1,1],
    ![0,1,0,0,0,0,0,-1]]

private def rightWeight (p i : Fin 8) : ℤ :=
  (if i = 1 then 1 else 0) - leftWeight p i

private theorem left_path (k : ℕ) :
    ShortPath (E₈.quantumDatum k) horizontal leftWeight := by
  refine ⟨by decide,by decide,?_,by decide⟩
  change ∀ (j : Fin 7) (i : Fin 8), leftWeight j.succ i =
    leftWeight j.castSucc i - E₈.cartan (horizontal j) i
  decide

private theorem right_path (k : ℕ) :
    ShortPath (E₈.quantumDatum k) (fun j : Fin 7 => horizontal j.rev)
      (fun j => rightWeight j.rev) := by
  refine ⟨by decide,by decide,?_,by decide⟩
  change ∀ (j : Fin 7) (i : Fin 8), rightWeight j.succ.rev i =
    rightWeight j.castSucc.rev i - E₈.cartan (horizontal j.rev) i
  decide

private theorem edge : ∀ l : Fin 7,
    leftWeight l.castSucc (horizontal l) = 1 ∧ rightWeight l.castSucc (horizontal l) = -1 ∧
    leftWeight l.succ (horizontal l) = -1 ∧ rightWeight l.succ (horizontal l) = 1 ∧
    ∀ j, j ≠ l.castSucc → j ≠ l.succ →
      leftWeight j (horizontal l) = 0 ∧ rightWeight j (horizontal l) = 0 := by decide

/-- The vertical fundamental weight occurs in the adjoint tensor cube. -/
theorem realizable_one (k : ℕ) : Realizable (E₈.quantumDatum k) (Pi.single 1 1) := by
  let X := WeightModule.tensor (adjoint k) (adjoint k)
  let Y := adjoint k
  have hq (j) (m : ℕ) (hm : 0 < m) (he : m ≤ 4 / 2) :
      quantumInteger ℂ ((E₈.quantumDatum k).param j) m ≠ 0 := by
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · rw [Nat.cast_one, quantumInteger_one]; exact one_ne_zero
    · simpa using two_ne k j
  obtain ⟨x,hx,ex⟩ := (left_path k).follow_of_bound (N := 4) (a := Pi.single 0 1)
    (funext (by decide)) (first_highest k) (fun b j => (bound_four k b j).1) hq
  obtain ⟨y,hy,ey⟩ := (right_path k).follow (a := Pi.single 7 1)
    (funext (by decide)) (highest k) (bound k)
  have h : Nonempty (ChainPair X Y (Pi.single 1 1) 7) := by
    refine ⟨⟨x,fun j => y j.rev,leftWeight,rightWeight,
      fun j => (hx j).toShortVector,fun j => ?_,?_,⟨(hx 0).ne,(hy _).ne⟩,?_,?_⟩⟩
    · simpa only [Fin.rev_rev] using (hy j.rev).toShortVector
    · intro j
      funext i
      simp [Pi.single_apply, rightWeight]
    · exact fun j hj he =>
        (show ∀ j, j ≠ 0 → leftWeight j 0 ≠ leftWeight 0 0 by decide) j hj (congrFun he 0)
    · intro i
      have split : ∀ i : Fin 8, i = 1 ∨ ∃ l, horizontal l = i := by decide
      rcases split i with rfl | ⟨l,rfl⟩
      · exact Or.inl (by decide)
      obtain ⟨p,q,r,s,z⟩ := edge l
      have e := ey l.rev
      simp only [Fin.rev_rev] at e
      refine Or.inr ⟨l,?_,p,q,r,s,(ex l).1,(ex l).2,?_,?_,z⟩
      · exact pow_one _
      · simpa only [Fin.rev_succ, Fin.rev_castSucc] using e.1
      · simpa only [Fin.rev_succ, Fin.rev_castSucc] using e.2
  obtain ⟨c⟩ := h
  exact ⟨_,_,c.highest⟩

end CatLib.WZW.E8Adjoint
