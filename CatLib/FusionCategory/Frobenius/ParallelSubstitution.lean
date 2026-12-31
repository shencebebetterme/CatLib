/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:07:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ParallelTurns
public import CatLib.FusionCategory.Frobenius.ProfiniteSubstitution

/-! # A profinite commutator word ignores the internal twist of a cable -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Double
open Disk.Intervals Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


variable {G : Type} [Group G] {s : ℕ → G} {N i j k l : ℕ}

def arc (s : ℕ → G) (i j : ℕ) : G := twist s i (j-i)

def gap (p k : ℕ) : ℕ := if p < k then k+1 else k

def Reads (z : Fin N) (a : Equiv.Perm (Fin N × G)) (x : G) : Prop :=
  ∀ g, a (z,g) = (z,x*g)

variable {z : Fin N} {a b : Equiv.Perm (Fin N × G)} {x y : G}

theorem Reads.mul (u : Reads z a x) (v : Reads z b y) : Reads z (a*b) (x*y) := by
  intro g
  rw [Equiv.Perm.mul_apply,v g,u (y*g),mul_assoc]

theorem Reads.inv (u : Reads z a x) : Reads z a⁻¹ x⁻¹ := by
  intro g
  apply a.injective
  rw [← Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,u (x⁻¹*g),mul_inv_cancel_left]

theorem Reads.unique (u : Reads z a x) (v : Reads z a y) : x = y := by
  simpa only [mul_one] using congrArg Prod.snd ((u 1).symm.trans (v 1))

theorem read_arc (h : Artin s (N+1)) (z : Fin N) (ij : i < j) (e : j ≤ N) :
    let X := arc s (gap z i) (gap z j)
    Commute (s z) X ∧
    ∃ c : G, (c = 1 ∨ c = (s z ^ 2)⁻¹) ∧ Reads z (arc (step s N) i j) (X*c) := by
  dsimp only [arc,gap]
  by_cases q : z.val < i
  · rw [ite_eq_left q,ite_eq_left (show z.val < j by omega),Nat.add_sub_add_right]
    refine ⟨?_,1,Or.inl rfl,?_⟩
    · exact restrict_twist h _ _ (by omega) _ fun k _ _ => h.far _ _ (by omega) (by omega)
    rw [mul_one]
    exact fun g => twist_left (by omega) z g q
  rw [ite_eq_right q]
  by_cases d : z.val < j
  · rw [ite_eq_left d,show j+1-i = j-i+1 by omega]
    exact ⟨(twist_local h _ _ _ (by omega) (by omega) (by omega)).symm,
      _,Or.inr rfl,fun g => twist_more h (by omega) _ g (by omega) (by omega)⟩
  rw [ite_eq_right d]
  refine ⟨?_,1,Or.inl rfl,?_⟩
  · exact restrict_twist h _ _ (by omega) _ fun k _ _ => (h.far k _ (by omega) (by omega)).symm
  rw [mul_one]
  exact fun g => twist_right (by omega) z g (by omega)

section
variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] {f : FreePair}

local instance permTop : TopologicalSpace (Equiv.Perm (Fin N × G)) := ⊥
local instance permDisc : DiscreteTopology (Equiv.Perm (Fin N × G)) := ⟨rfl⟩

theorem Reads.word (u : Reads z a x) (v : Reads z b y) (f : FreePair) :
    Reads z (evaluate a b f) (evaluate x y f) := by
  refine free_induction (fun w => Reads z (evaluate a b w) (evaluate x y w)) f ?_
    (by simpa) (by simpa) (by simp [Reads]) ?_ ?_
  · unfold Reads
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro g
    exact isClosed_eq ((continuous_of_discreteTopology (f := fun t : Equiv.Perm (Fin N × G) =>
      t (z,g))).comp (evaluate a b).continuous)
      ((continuous_of_discreteTopology (f := fun t : G => (z,t*g))).comp (evaluate x y).continuous)
  · intro g h e d
    rw [map_mul,map_mul]; exact e.mul d
  intro g e
  rw [map_inv,map_inv]; exact e.inv

theorem read_word (w : PentagonWord f) (h : Artin s (N+1)) (z : Fin N)
    (ij : i < j) (jn : j ≤ N) (kl : k < l) (ln : l ≤ N) :
    Reads z (evaluate (arc (step s N) i j) (arc (step s N) k l) f)
      (evaluate (arc s (gap z i) (gap z j)) (arc s (gap z k) (gap z l)) f) := by
  obtain ⟨u,c,r,p⟩ := read_arc h z ij jn
  obtain ⟨v,d,t,q⟩ := read_arc h z kl ln
  have m := p.word q f
  rcases r with rfl|rfl <;> rcases t with rfl|rfl
  · simpa only [mul_one] using m
  · rw [mul_one,w.drop_second (u.pow_left 2).inv_left (v.pow_left 2).inv_left] at m
    exact m
  · rw [mul_one,w.drop_first (u.pow_left 2).inv_left (v.pow_left 2).inv_left] at m
    exact m
  rw [w.drop (u.pow_left 2).inv_left (v.pow_left 2).inv_left
    (u.pow_left 2).inv_left (v.pow_left 2).inv_left (Commute.refl _)] at m
  exact m

end

end CatLib.Frobenius.Growth.Double
