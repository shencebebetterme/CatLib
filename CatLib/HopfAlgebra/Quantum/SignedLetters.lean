/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:24:37 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.VectorOrbit

/-! # Connectedness and opposition of the defining orbits in types C and D -/

@[expose] public section
namespace CatLib.QuantumGroup.MinusculeOrbit.Signed
variable {n : ℕ} (fork : Bool) (hn : 4 ≤ n ∨ fork = false) (pos : 0 < n)

def lowest (pos : 0 < n) : Bool × Fin n := (false,⟨0,pos⟩)

theorem low (i : Fin n) : (vector fork hn).label (lowest pos) i ≤ 0 := by
  change label fork (lowest pos) i ≤ 0
  simp [label,lowest,entry,diff]
  split_ifs <;> omega

theorem edge : ∃ i, (vector fork hn).label (lowest pos) i = -1 := by
  refine ⟨⟨0,pos⟩,?_⟩
  change label fork (lowest pos) ⟨0,pos⟩ = -1
  simp [label,lowest,entry,diff]

theorem opposite (b : Bool × Fin n) :
    (vector fork hn).label (!b.1,b.2) = -(vector fork hn).label b := by
  funext i
  change label fork (!b.1,b.2) i = -label fork b i
  cases b with | mk s x => cases s <;> simp [label]

theorem connected (p : Bool × Fin n → Prop) (start : p (lowest pos))
    (step : ∀ i b, p b → p ((vector fork hn).reflect i b)) : ∀ b, p b := by
  change ∀ i b, p b → p (move fork i b) at step
  have along (s : Bool) (x : Fin n) : p (s,x) ↔ p (s,⟨0,pos⟩) := by
    obtain ⟨x,hx⟩ := x
    induction x with
    | zero => rfl
    | succ x ih =>
      let i : Fin n := ⟨x,by omega⟩
      have h : i.val+1 < n := hx
      have ne : (⟨x+1,hx⟩ : Fin n) ≠ i := by simp [i]
      rw [← ih i.isLt]
      constructor
      · intro hp
        simpa [move,ne,turn,h,mate,show i.val = x from rfl,hx] using step i _ hp
      intro hp
      simpa [move,turn,h,mate,i,hx] using step i (s,i) hp
  have neg (x : Fin n) := (along false x).mpr start
  let i : Fin n := ⟨n-1,by omega⟩
  have h : ¬i.val+1 < n := by dsimp [i]; omega
  have cross : p (true,mate fork i) := by simpa [move,turn,h] using step i _ (neg i)
  rintro ⟨(_|_),x⟩
  · exact neg x
  exact (along true x).mpr ((along true _).mp cross)

end CatLib.QuantumGroup.MinusculeOrbit.Signed
