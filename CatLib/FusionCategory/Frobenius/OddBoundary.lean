/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:44:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairLaws
public import CatLib.FusionCategory.Frobenius.HomogeneousAction

/-! # Boundary detection beyond twice the coefficient rank

At the last odd size the primitives for omitted marks give a pair
frame in homogeneous coordinates. A nonzero central difference
contradicts centerlessness of the affine image.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Sphere Disk.Cuts Boundary groupCohomology TwistQuotient Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S


namespace Chord
open AffineImage

variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]

theorem odd_joint (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 7 ≤ S.card)
    (dim : S.card = 2 * finrank ℂ B + 1) (irr : B.ρ.IsIrreducible) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  let ρ := homogeneous b
  let F := delta ρ
  have data := laws ok ρ hr
  have omitOne (m : S) : ∃ v : B, ∀ i j : S, i < j → m ≠ i → m ≠ j → Solves B b v i j := by
    obtain ⟨x,hx⟩ := local_edges B b ok (by omega) hb (S.erase m.val)
      (Finset.card_erase_lt_of_mem m.property)
    exact ⟨x,fun i j e a c => hx i j e
      (Finset.mem_erase.mpr ⟨fun h => a (Subtype.ext h.symm),i.property⟩)
      (Finset.mem_erase.mpr ⟨fun h => c (Subtype.ext h.symm),j.property⟩)⟩
  choose x hx using omitOne
  let v (i : S) : B × ℂ := (x i,1)
  have solves {i j : S} (ij : i < j) (m : S) :
      F i j (v m) = 0 ↔ Solves B b (x m) i j := by
    unfold F delta
    rw [both_lt ij]
    exact zero_iff b _ _
  have support (i j m : S) (a : m ≠ i) (c : m ≠ j) : F i j (v m) = 0 := by
    rcases lt_trichotomy i j with ij|eq|ji
    · exact (solves ij m).mpr (hx m i j ij a c)
    · subst j; rw [show F i i = 0 from data.diag i]; rfl
    rw [show F i j = F j i from data.symm _ _]
    exact (solves ji m).mpr (hx m j i ji c a)
  have fails (i : S) : ∃ j, F i j (v i) ≠ 0 := by
    by_contra! no
    apply bad
    apply global_of_edges B b (x i)
    intro j k jk
    apply (solves jk i).mp
    by_cases a : i = j
    · subst j; exact no k
    by_cases c : i = k
    · subst k; rw [show F j i = F i j from data.symm _ _]; exact no j
    exact support j k i a c
  have rank : Fintype.card S + 1 = 2 * finrank ℂ (B × ℂ) := by
    rw [Fintype.card_coe,finrank_prod,finrank_self]
    omega
  obtain ⟨p⟩ := pairFrame v F support fails rank (by rwa [Fintype.card_coe])
  obtain ⟨i,j,ne,cen⟩ := p.central support data fails
  have nontriv := nontrivial_of_failure B ok (by omega) b hb bad
  let z := bothEnds n r i j
  have hz : send b z = 1 := by
    apply AffineImage.central b irr nontriv bad
    have le : ⊤ ≤ (Subgroup.centralizer {send b z}).comap (send b) := by
      apply generated
      intro k l kl
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      change send b (edge n r k l) * send b z = send b z * send b (edge n r k l)
      rw [← map_mul,← map_mul,← same,map_mul,map_mul,← both_lt kl]
      have c := ((cen k l).symm.add_left (Commute.one_left _)).add_right (Commute.one_right _)
      simpa only [F,delta,sub_add_cancel] using c.eq
    intro g
    obtain ⟨t,rfl⟩ := onto b g
    exact Subgroup.mem_centralizer_singleton_iff.mp (le (Subgroup.mem_top t))
  apply ne
  change homogeneous b z - 1 = 0
  rw [sub_eq_zero,← map_one (homogeneous b),same,hz,map_one]

end Chord

theorem boundary_beyond_double {d : ℕ} (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : 2*d < S.card) : FaceDetection n r S d := by
  intro B _ dim ss
  apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
  intro C _ irr sub
  by_cases e : 2 * finrank ℂ C + 2 ≤ S.card
  · exact Chord.even_joint C ok (by omega) irr e
  exact Chord.odd_joint C hr ok (by omega) (by omega) irr

end CatLib.Frobenius.External
