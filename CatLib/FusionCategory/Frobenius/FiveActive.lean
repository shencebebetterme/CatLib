/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonChords
public import CatLib.FusionCategory.Frobenius.AffineImage

/-! # Boundary detection for five active marks in any number of strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Sphere Disk.Cuts Hodge Hodge.Polygon Boundary groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {S : Finset ℕ}

private theorem fixed_pair {V : Type} (a : Ordered r 4 →* Equiv.Perm V) (v : V)
    (h : a (Four.zero r) v = v) (k : a (Four.one r) v = v) : ∀ g, a g v = v := by
  let K : Subgroup (Ordered r 4) := {
    carrier := {g | a g v = v}
    one_mem' := by change a 1 v = v; rw [map_one]; rfl
    mul_mem' := by
      intro g t hg ht
      change a (g*t) v = v
      rw [map_mul,Equiv.Perm.mul_apply,show a t v = v from ht]
      exact hg
    inv_mem' := by
      intro g hg
      change a g⁻¹ v = v
      rw [map_inv]
      exact (a g).symm_apply_eq.mpr (Eq.symm hg) }
  have le : ⊤ ≤ K := by
    rw [← Four.generate,Subgroup.closure_le]
    rintro _ (rfl|rfl|e)
    · exact h
    · exact k
    exact e.elim
  exact fun g => le (Subgroup.mem_top g)

namespace Chord
open AffineImage

variable (ok : S ⊆ Finset.Icc 1 n) (size : S.card = 5)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
include ok size

theorem joint_five_of_curves [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    (curves : JointRestriction (Five.curves r)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro b hb
  by_contra bad
  have nt := nontrivial_of_failure B ok size.ge b hb bad
  let u := S.orderIsoOfFin size
  obtain ⟨q,surj,eq⟩ := contract u (send b) ok (onto b) (central b irr nt bad)
  apply bad
  apply detect b irr curves q surj
  have along {s x y : Diagonal} (e : Edge s x y) :
      ∃ v : B, ∀ t, motion b (q (Five.chart.edge r e t)) v = v := by
    let U : Finset ℕ := {(u x.1).val,(u x.2).val,(u y.1).val,(u y.2).val}
    have card : U.card ≤ 4 := by
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_three)
    obtain ⟨v,hv⟩ := local_edges B b ok size.ge hb U (by omega)
    have fix (d : Diagonal) (hd : Hodge.diagonal d) (i : (u d.1).val ∈ U)
        (j : (u d.2).val ∈ U) : motion b (q (Five.chart.loopAt r d)) v = v := by
      rw [eq _ hd,atPair,send_apply]
      have h := hv _ _ (u.strictMono (show d.1 < d.2 from
        Fin.lt_def.mpr (by have := hd.1; omega))) i j
      unfold Solves at h
      rw [← h,sub_sub_cancel]
    refine ⟨v,fixed_pair ((motion b).comp (q.comp (Five.chart.edge r e))) v ?_ ?_⟩
    · simp only [MonoidHom.comp_apply,(Five.chart.endpoints r e).1]
      exact fix x e.start (by simp [U]) (by simp [U])
    · simp only [MonoidHom.comp_apply,(Five.chart.endpoints r e).2]
      exact fix y e.finish (by simp [U]) (by simp [U])
  intro j
  fin_cases j
  · exact along side0
  · exact along side1
  · exact along side3

theorem joint_five [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    (forms : OrderedFormsAt r) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B :=
  joint_five_of_curves ok size B irr (Five.joint forms)

end Chord

theorem OrderedFormsAt.five_active (forms : OrderedFormsAt r)
    (ok : S ⊆ Finset.Icc 1 n) (size : S.card = 5) :
    JointRestriction (fun f : OrderedFace n S => (f.cut r).subtype) := by
  intro B _ ss b hb
  apply joint_of_irreducible (fun f : OrderedFace n S => (f.cut r).subtype)
    (fun C _ irr => Chord.joint_five ok size C irr forms) B ss b
  exact fun j => (trivialAlong_iff _ _).mpr (hb j)

end CatLib.Frobenius.External
