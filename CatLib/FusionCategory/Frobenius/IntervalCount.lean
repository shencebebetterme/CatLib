/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:58:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalGrowth
public import CatLib.FusionCategory.Frobenius.PairGrowth
public import CatLib.FusionCategory.Frobenius.SixBoundary

/-! # Counting the independent directions of nested face primitives -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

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

/-- Starting with two omitted marks, each further removal from the
right adds at least two dimensions. The first mark can be any of the
first three positions, allowing the four-mark test to choose it. -/
theorem interval_count (size : 7 ≤ S.card) : 2 * S.card ≤ finrank ℂ B + 6 := by
  let g := S.orderIsoOfFin rfl
  let f (i : ℕ) := g ⟨i % S.card,Nat.mod_lt _ (by omega)⟩
  let pos (x : S) := (g.symm x).val
  have index (i : ℕ) (hi : i < 2 * S.card) :
      pos (f i) = if i < S.card then i else i - S.card := by
    simp only [pos,f,OrderIso.symm_apply_apply]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have at_f (i : ℕ) (hi : i < S.card) : pos (f i) = i := by
    rw [index _ (by omega),ite_eq_left hi]
  have lt (i j : S) : i < j ↔ pos i < pos j := g.symm.lt_iff_lt.symm
  have le (i j : S) : i ≤ j ↔ pos i ≤ pos j := g.symm.le_iff_le.symm
  have step (i : ℕ) (hi : i+1 < S.card) : Gap (f i) (f (i+1)) := by
    constructor
    · rw [lt,at_f _ (by omega),at_f _ hi]; omega
    intro j
    rw [le,le,at_f _ (by omega),at_f _ hi]; omega
  have cyc (i : ℕ) (hi : i < S.card+2) : CyclicGap (f i) (f (i+1)) := by
    by_cases h : i+1 < S.card
    · exact .inl (step _ h)
    by_cases e : i+1 = S.card
    · right
      rw [lt,index _ (by omega),index _ (by omega)]
      constructor
      · split_ifs <;> omega
      intro j
      have hj : pos j < S.card := (g.symm j).isLt
      rw [le,le,index _ (by omega),index _ (by omega)]
      split_ifs <;> omega
    left
    constructor
    · rw [lt,index _ (by omega),index _ (by omega)]
      split_ifs <;> omega
    intro j
    rw [le,le,index _ (by omega),index _ (by omega)]
    split_ifs <;> omega
  have run (b : ℕ) (small : b ≤ 2)
      (h : finrank ℂ (K {f b,f (b+1),f (b+2),f (b+3)}) + 4 ≤ finrank ℂ B + 1) :
      2 * S.card ≤ finrank ℂ B + 6 := by
    let P (k : ℕ) := Set.Icc (f b) (f (b+k-1))
    have top : 3 ≤ finrank ℂ (K (P (S.card-2))) := by
      let j := b+S.card-2
      have upper := cyc (j-1) (by unfold j; omega)
      rw [Nat.sub_add_cancel (by unfold j; omega : 1 ≤ j)] at upper
      have bound := w.pair_growth (by omega) upper (cyc j (by unfold j; omega)) (cyc (j+1) (by unfold j; omega))
      apply bound.trans
      apply Submodule.finrank_mono
      have inc : P (S.card-2) ⊆ ({f j,f (j+1)} : Set S)ᶜ := by
        intro i hi
        simp only [P,Set.mem_Icc,le] at hi
        rw [at_f _ (by omega),at_f _ (by omega)] at hi
        simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl|rfl)
        all_goals
          unfold j at *
          rw [index _ (by omega)] at hi
          split_ifs at hi <;> omega
      exact fun _ m i j a c => m i j (inc a) (inc c)
    have grow (k : ℕ) (lo : 4 ≤ k) (hi : k+3 ≤ S.card) :
        finrank ℂ (K (P (k+1))) + 2 ≤ finrank ℂ (K (P k)) := by
      have ly := step (b+k-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ b+k)] at ly
      have ord : (f (b+k) < f (b+k+1) ∧ f (b+k+1) < f (b+k+2)) ∨
          (f (b+k) < f (b+k+1) ∧ f (b+k+2) < f b) ∨
          (f (b+k+1) < f (b+k+2) ∧ f (b+k+2) < f b) := by
        simp only [lt]
        rw [at_f b (by omega),at_f (b+k) (by omega),index (b+k+1) (by omega),
          index (b+k+2) (by omega)]
        split_ifs <;> omega
      have a := w.shrink_right (by omega) (step b (by omega)).lt (step (b+1) (by omega))
        (show f (b+2) ≤ f (b+k-1) by rw [le,at_f _ (by omega),at_f _ (by omega)]; omega)
        ly (cyc (b+k) (by omega)) (cyc (b+k+1) (by omega)) ord
      unfold P
      rwa [show b+(k+1)-1 = b+k by omega]
    have count (k : ℕ) (lo : 4 ≤ k) (hi : k+2 ≤ S.card) :
        2 * S.card ≤ finrank ℂ (K (P k)) + 2*k + 1 := by
      induction rest : S.card - (k+2) generalizing k with
      | zero =>
        rw [show k = S.card-2 by omega]
        omega
      | succ m ih =>
        have := ih (k+1) (by omega) (by omega) (by omega)
        have := grow k lo (by omega)
        omega
    have eq : P 4 = {f b,f (b+1),f (b+2),f (b+3)} := by
      ext i
      have eq (x y : S) : x = y ↔ pos x = pos y :=
        (show Function.Injective pos from Fin.val_injective.comp g.symm.injective).eq_iff.symm
      simp only [P,Set.mem_Icc,Set.mem_insert_iff,Set.mem_singleton_iff,le,eq]
      rw [at_f b (by omega),at_f (b+1) (by omega),at_f (b+2) (by omega),at_f (b+3) (by omega),
        at_f (b+4-1) (by omega)]
      omega
    have last := count 4 (by omega) (by omega)
    rw [eq] at last
    omega
  rcases w.some_four (by omega) (step 0 (by omega)) (step 1 (by omega))
      (step 2 (by omega)) (step 3 (by omega)) (step 4 (by omega)) (step 5 (by omega)) with h|h|h
  · exact run 0 (by decide) h
  · exact run 1 (by decide) h
  exact run 2 (by decide) h

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

/-- Detection by ordered boundary faces for d < 2s - 6. -/
theorem boundary_intervals {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 6 < 2 * S.card) : FaceDetection n r S d := by
  rcases size.eq_or_lt with eq|big
  · exact boundary_below_marks hr ok size (by omega)
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub b hb
  by_contra bad
  choose x hx using Chord.omitted C b ok (by omega) hb
  have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
  have := w.interval_count big
  omega

end CatLib.Frobenius.External
