/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:14:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortPath
public import CatLib.Modular.WZW.ExceptionalPair

/-! # The E₇ fundamental vector at the vertical node

Deleting the vertical node leaves an A₆ chain. The adjoint highest
vector and the minuscule highest vector generate opposite strings
of seven weights along this chain. Their quantum contraction has
degree one on the deleted node and zero on the chain.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open QuantumGroup QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : ℕ}

private def horizontal : Fin 6 → Fin 7 := ![0,2,3,4,5,6]

private def leftWeight : Fin 7 → Fin 7 → ℤ :=
  ![![1,0,0,0,0,0,0],
    ![-1,0,1,0,0,0,0],
    ![0,0,-1,1,0,0,0],
    ![0,1,0,-1,1,0,0],
    ![0,1,0,0,-1,1,0],
    ![0,1,0,0,0,-1,1],
    ![0,1,0,0,0,0,-1]]

private def rightWeight (p i : Fin 7) : ℤ :=
  (if i = 1 then 1 else 0) - leftWeight p i

private theorem left_path (k : ℕ) :
    ShortPath (E₇.quantumDatum k) horizontal leftWeight := by
  refine ⟨by decide,by decide,?_,by decide⟩
  change ∀ (j : Fin 6) (i : Fin 7), leftWeight j.succ i =
    leftWeight j.castSucc i - E₇.cartan (horizontal j) i
  decide

private theorem right_path (k : ℕ) :
    ShortPath (E₇.quantumDatum k) (fun j : Fin 6 => horizontal j.rev)
      (fun j => rightWeight j.rev) := by
  refine ⟨by decide,by decide,?_,by decide⟩
  change ∀ (j : Fin 6) (i : Fin 7), rightWeight j.succ.rev i =
    rightWeight j.castSucc.rev i - E₇.cartan (horizontal j.rev) i
  decide

private theorem right_module (hk : 1 ≤ k) :
    ∃ (Y : WeightModule (E₇.quantumDatum k)) (y : Y.obj.V),
      GradedHighest (Pi.single 6 1) Y y ∧ (∀ b j, -2 ≤ Y.p.degree b j ∧ Y.p.degree b j ≤ 2) := by
  let a : Weight .E₇ k := ⟨Pi.single 6 1, by
    simpa [level, Pi.single_apply, show E₇.comark 6 = 1 by decide] using hk⟩
  have ha : a.IsMinuscule := by
    rw [a.minuscule_iff]
    change Weight.dualLevel (⟨Pi.single 6 1, _⟩ : Weight E₇ k) ≤ 1
    simp [Weight.dualLevel, Pi.single_apply, show E₇.dualMark 6 = 1 by decide]
  refine ⟨_,_,a.minuscule_gradedHighest ha,?_⟩
  intro b j
  change -2 ≤ (a.minusculeOrbit ha).label b j ∧ (a.minusculeOrbit ha).label b j ≤ 2
  have := (a.minusculeOrbit ha).bound b j
  omega

private theorem edge : ∀ l : Fin 6,
    leftWeight l.castSucc (horizontal l) = 1 ∧ rightWeight l.castSucc (horizontal l) = -1 ∧
    leftWeight l.succ (horizontal l) = -1 ∧ rightWeight l.succ (horizontal l) = 1 ∧
    ∀ j, j ≠ l.castSucc → j ≠ l.succ →
      leftWeight j (horizontal l) = 0 ∧ rightWeight j (horizontal l) = 0 := by decide

/-- Realization of the fundamental weight at node 1 (the 912-dimensional
classical representation) by a contraction inside the minuscule cube. -/
theorem realizable_E₇_one (hk : 1 ≤ k) :
    Realizable (E₇.quantumDatum k) (Pi.single 1 1) := by
  obtain ⟨X,u,hu,hX⟩ := adjoint_E₇ hk
  obtain ⟨Y,v,hv,hY⟩ := right_module hk
  obtain ⟨x,hx,ex⟩ := (left_path k).follow (a := Pi.single 0 1)
    (funext (by decide)) hu hX
  obtain ⟨y,hy,ey⟩ := (right_path k).follow (a := Pi.single 6 1)
    (funext (by decide)) hv hY
  have h : Nonempty (ChainPair X Y (Pi.single 1 1) 6) := by
    refine ⟨⟨x,fun j => y j.rev,leftWeight,rightWeight,
      fun j => (hx j).toShortVector,fun j => ?_,?_,⟨(hx 0).ne,(hy _).ne⟩,?_,?_⟩⟩
    · simpa only [Fin.rev_rev] using (hy j.rev).toShortVector
    · intro j
      funext i
      simp [Pi.single_apply, rightWeight]
    · exact fun j hj he =>
        (show ∀ j, j ≠ 0 → leftWeight j 0 ≠ leftWeight 0 0 by decide) j hj (congrFun he 0)
    · intro i
      have split : ∀ i : Fin 7, i = 1 ∨ ∃ l, horizontal l = i := by decide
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

end CatLib.WZW.DynkinType
