/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:39:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleGrowth
public import CatLib.FusionCategory.Frobenius.FourKernel

/-! # Rank two forced by a minimal complementary kernel -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem forced_rank {i m j p q : S} (size : 6 ≤ S.card)
    (adj : (CyclicGap i m ∧ CyclicGap m j) ∨ (CyclicGap j m ∧ CyclicGap m i))
    (g : Gap p q) (outside : ∀ k, k = p ∨ k = q → k ≠ i ∧ k ≠ m ∧ k ≠ j)
    (small : finrank ℂ (K ({i,m} : Set S)ᶜ) ≤ 2) : ¬ Thin (F i j) := by
  intro thin
  have hit : F i j (v i) ≠ 0 ∧ F i j (v j) ≠ 0 := by
    rcases adj with ⟨a,b⟩|⟨a,b⟩
    · exact w.hit_next size a b
    rw [w.rules.symm]
    exact (w.hit_next size a b).symm
  obtain ⟨t,e⟩ := w.small_pair adj hit.1 small
  have nt : t ≠ 0 := by rintro rfl; exact hit.1 (e.trans (zero_smul _ _))
  obtain ⟨k,hk,h⟩ := w.reaches i g (outside p (.inl rfl)).1 (outside q (.inr rfl)).1
  have im : i ≠ m := adj.elim (fun a => a.1.ne) (fun a => a.2.ne.symm)
  have ij : i ≠ j := adj.elim (fun a => CyclicGap.two w.size a.1 a.2)
    (fun a => (CyclicGap.two w.size a.1 a.2).symm)
  have z := kill_apply (w.kills (k := i) (l := k) thin hit.2 ij.symm
    (outside k hk).2.2.symm (by unfold Separated; grind)).2 (v i)
  rw [e,map_smul,map_sub,w.support i k m im.symm (outside k hk).2.1.symm,sub_zero] at z
  exact smul_ne_zero nt h z

/-- If the upper short diagonal has rank at least two, an extension
from the lower endpoint of the opposite diagonal gives codimension four.
The four marks need not be in increasing order. -/
theorem four_extended (size : 6 ≤ S.card)
    {a b c d p q : S} (ac : F a c (v a) ≠ 0) (ca : F a c (v c) ≠ 0)
    (e : Extension n r a c d b p q) (bd : ¬ Thin (F b d))
    (ab : a ≠ b) (ac' : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd' : b ≠ d) (cd : c ≠ d) :
    finrank ℂ (K {a,b,c,d}) + 4 ≤ finrank ℂ B + 1 := by
  let P : Finset S := {a,b,c,d}
  have ha : a ∈ P := by simp [P]
  have hb : b ∈ P := by simp [P]
  have hc : c ∈ P := by simp [P]
  have hd : d ∈ P := by simp [P]
  have card : P.card = 4 := by simp [P,ab,ac',ad,bc,bd',cd]
  suffices finrank ℂ (K P) + P.card ≤ finrank ℂ B + 1 by
    rw [card] at this
    rwa [show (P : Set S) = {a,b,c,d} by ext; simp [P]] at this
  apply w.codimension_of_vanishing size hb hd bd' bd
  intro t u eq fix zb zd
  have za := w.bridge eq e ac (fix _ _ ha hc) (fix _ _ ha hd) zd
  have zc := w.propagate eq (fix _ _ hc ha) (by rwa [w.rules.symm c a]) za
  intro k hk
  simp only [P,Finset.mem_insert,Finset.mem_singleton] at hk
  grind

end WindowWitness
end CatLib.Frobenius.External.Chord
