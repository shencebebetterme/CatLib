/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:02:25 +08:00
-/
module

public import CatLib.Models.WZW.Fields.CentralPhase

/-! # Adjoint generation from the vector sector

The vector reaches the sector of trivial spin parity. A loop there
allows passage from even walks to arbitrary walks. In type D a second
character detects even length instead.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

open SlTwo (realField)
variable {t : DynkinType} {k : ℕ}
local notation "O" => Weight.vacuum t k
local notation "D" => t.charge k
local notation "N" => t.verlinde k

open Corner
structure VectorSector (v : Weight t k) (a : Weight t 1) : Prop where
  integral : Integral a
  reach : ∀ P : Weight t k → Prop, P O →
    (∀ x y, mult v x y ≠ 0 → P x → P y) → ∀ x, value a x = 1 → P x

namespace VectorSector
variable {a b : Weight t 1} {v : Weight t k} {S : Weight t k → Prop}

theorem with_loop (g : VectorSector v a) (x : Weight t k)
    (p : value a x = 1) (m : mult v x x ≠ 0)
    (s : FusionClosed S) (d : Diagonal S v) : ∀ y, Diagonal S y := by
  have j := g.reach _ s.adjoint.vacuum (fun _ _ r => s.adjoint.mul r d) x p
  have u := j _ m
  intro y z r
  exact g.reach _ s.vacuum (fun _ _ l => s.mul l u) z (neutral g.integral r)

theorem with_sign (g : VectorSector v a) (h : Integral b)
    (p : value b v = -1) (dual : D v = v) (s : FusionClosed S)
    (d : Diagonal S v) : ∀ y, Diagonal S y := by
  let P (x : Weight t k) := (value b x = 1 ∧ S x) ∨
    (value b x = -1 ∧ ∀ y, mult v x y ≠ 0 → S y)
  have step (x y) (m : mult v x y ≠ 0) (r : P x) : P y := by
    have f := selection h m
    rw [p] at f
    rcases r with ⟨u,j⟩|⟨u,j⟩
    · right
      refine ⟨by simpa [u] using f,?_⟩
      intro z w
      rw [mult_comm] at m w
      obtain ⟨l,m₁,m₂⟩ := support_assoc m w
      have e : mult l v v ≠ 0 := by rwa [← mult_diagonal,dual]
      exact s.mul m₂ j (d _ e)
    left
    exact ⟨by simpa [u] using f,j _ m⟩
  intro y z m
  have f := g.reach P (Or.inl ⟨at_vacuum b,s.vacuum⟩) step z (neutral g.integral m)
  rcases f with ⟨_,u⟩|⟨u,_⟩
  · exact u
  rw [neutral h m] at u
  norm_num at u

end VectorSector
end CatLib.WZW
