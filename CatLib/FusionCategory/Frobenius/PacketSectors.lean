/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:53:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanAverages

/-! # The two possible discrepancies for a packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect

/-- Only the part fixed by all twists away from c commuting in the representation can matter. -/
def sector (c p q : S) : Submodule ℂ B :=
  exclusive B r (T c p) (T c q) ⊓
    ⨅ a : S, ⨅ d : S, ⨅ (_ : a ≠ c), ⨅ (_ : d ≠ c),
      ⨅ (_ : Commute (B.ρ (T c p)) (B.ρ (T a d))),
      ⨅ (_ : Commute (B.ρ (T c q)) (B.ρ (T a d))),
        LinearMap.ker (B.ρ (T a d) - 1)

def sectors (c p q : S) := (sector B c p q).prod (sector B c q p)

variable {B} {b : cocycles₁ B} {x : S → B} {c : S}
    (w : WindowWitness B b x)
local notation "A" => T c p
local notation "C" => T c q

private theorem omit_fix {i j k : S} (w : WindowWitness B b x) (ik : i ≠ k) (jk : j ≠ k) :
    transform b (T i j) (x k) = x k := by
  have e : B.ρ (T i j) (x k) - x k = b (T i j) := w.omitMark k i j ik jk
  change B.ρ _ _ - b _ = _
  rw [← e,sub_sub_cancel]

include w

/-- Two twist matrices can commute even when the braid elements do not.
Their four endpoints admit an omitted mark, hence a common affine origin. -/
theorem matrix_average {a d : S} (comm : Commute (B.ρ A) (B.ρ (T a d))) {z u : B}
    (az : transform b A z = z) (tu : transform b (T a d) u = u) :
    transform b (T a d) (around B r A z u) = around B r A z u := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({c,p,a,d} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      have := Finset.card_insert_le c ({p,a,d} : Finset S)
      have : ({p,a,d} : Finset S).card ≤ 3 := Finset.card_le_three
      have := w.size
      omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact around_matrix w.level comm (a := x k) (omit_fix w (Ne.symm hk.1) (Ne.symm hk.2.1))
    (omit_fix w (Ne.symm hk.2.2.1) (Ne.symm hk.2.2.2)) az tu

theorem in_sector {z : B} (az : transform b A z = z) (cz : transform b C z = z) :
    around B r A z (x c) - around B r C z (around B r A z (x c)) ∈ sector B c p q := by
  rw [sector,Submodule.mem_inf]
  refine ⟨exclusive_part w.level (both_period w.ok _ _) (both_period w.ok _ _) (touching w.ok c p q) z _,?_⟩
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  intro a d ac dc ha hc
  have f := matrix_average w ha az (omit_fix w ac dc)
  have g := matrix_average w hc cz f
  rw [LinearMap.sub_apply,End.one_apply,← difference b,f,g,sub_self]

theorem packet_split (cp : c ≠ p) (cq : c ≠ q) :
    ∃ z : B, ∃ v ∈ sectors B c p q,
      transform b (D c) z = z ∧
      ∀ i : S, i ≠ c →
        (Commute A (D i) → transform b (D i) (z + v.1) = z + v.1) ∧
        (Commute C (D i) → transform b (D i) (z + v.2) = z + v.2) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q,c} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt Finset.card_le_three (lt_of_lt_of_le (by decide) w.size))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have az : transform b A (x k) = x k := omit_fix w (Ne.symm hk.2.2) (Ne.symm hk.1)
  have cz : transform b C (x k) = x k := omit_fix w (Ne.symm hk.2.2) (Ne.symm hk.2.1)
  let u := around B r A (x k) (x c)
  let v := around B r C (x k) (x c)
  let z := around B r C (x k) u
  have swap : z = around B r A (x k) v := around_swap r (touching w.ok c q p) _ _
  refine ⟨z,(u-z,v-z),⟨in_sector w az cz,?_⟩,?_,?_⟩
  · change v-z ∈ sector B c q p
    rw [swap]
    exact in_sector w cz az
  · have f : transform b C z = z := around_fixes (both_period w.ok _ _) cz _
    have g : transform b A z = z := by rw [swap]; exact around_fixes (both_period w.ok _ _) az _
    have inv : (transform b C)⁻¹ z = z := by exact (Equiv.symm_apply_eq _).mpr f.symm
    rw [packetStep,map_mul,map_inv,Equiv.Perm.mul_apply,inv,g]
  intro i ic
  have fix : transform b (D i) (x c) = x c := by
    change B.ρ _ _ - b _ = _
    rw [← solve_step w cp cq ic,sub_sub_cancel]
  simp only [add_sub_cancel]
  exact ⟨fun h => around_commuting w.level h az fix,fun h => around_commuting w.level h cz fix⟩

end CatLib.Frobenius.External.Chord.PacketTest
