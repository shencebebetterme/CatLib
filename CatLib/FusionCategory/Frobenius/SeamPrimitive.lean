/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 21:25:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedForms

/-! # Primitives compatible with the seam of an edge

The seam commutes with both endpoint loops. Naturality makes the
segment invariant under the seam, so averaging both endpoint
primitives by its finite cyclic action leaves the segment unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge
open Sphere Boundary groupCohomology ArtinBraid Disk Disk.Cuts Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G : Type} [Group G] {B : Rep.{0} ℂ G} (b : cocycles₁ B) {r : ℕ}

private def residualAt (v : B) : cocycles₁ B :=
  ⟨fun g => b g - (B.ρ g v - v),(mem_cocycles₁_iff _).mpr fun g h => by
    rw [(mem_cocycles₁_iff b).mp b.2,map_mul,Module.End.mul_apply,map_sub,map_sub]
    abel⟩

private def adjust (r : ℕ) (g : G) (v : B) : B := v + primitive (residualAt b v) r g

private theorem adjusted (hr : 0 < r) {g x : G} (hg : g^r = 1) (comm : Commute g x)
    (v : B) (hv : B.ρ x v - v = b x) :
    B.ρ g (adjust b r g v) - adjust b r g v = b g ∧
    B.ρ x (adjust b r g v) - adjust b r g v = b x := by
  let c := residualAt b v
  have zero : c x = 0 := sub_eq_zero.mpr hv.symm
  have fix (i : ℕ) : B.ρ x (c (g^i)) = c (g^i) := by
    have h := congrArg (fun t => c t) (comm.pow_left i).eq
    rw [(mem_cocycles₁_iff c).mp c.2,(mem_cocycles₁_iff c).mp c.2,zero,map_zero,zero_add,add_zero] at h
    exact h.symm
  have eq : B.ρ x (primitive c r g) = primitive c r g := by
    simp only [primitive,map_smul,map_neg,map_sum,fix]
  unfold adjust
  constructor
  · rw [map_add,add_sub_add_comm,primitive_eq _ hr hg]
    exact add_sub_cancel _ _
  · rw [map_add,eq,add_sub_add_comm,sub_self,add_zero,hv]

private theorem adjust_sub {g : G} (v w : B) (hv : B.ρ g (v-w) = v-w) :
    adjust b r g v - adjust b r g w = v-w := by
  have fix (i : ℕ) : B.ρ (g^i) (v-w) = v-w := by
    induction i with
    | zero => rw [pow_zero,map_one,Module.End.one_apply]
    | succ i h => rw [pow_succ,map_mul,Module.End.mul_apply,hv,h]
  have eq (i : ℕ) : residualAt b v (g^i) = residualAt b w (g^i) := by
    have h := fix i
    rw [map_sub] at h
    change b _ - (B.ρ _ v - v) = b _ - (B.ρ _ w - w)
    rw [eq_add_of_sub_eq h]
    abel
  simp only [adjust,primitive,eq,add_sub_add_comm,sub_self,add_zero]

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Ordered r n) V} {p : Packets n}

theorem Packets.loop_commute (p : Packets n) (r : ℕ) {s x : Diagonal}
    (hs : diagonal s) (hx : diagonal x) (nc : ¬ crosses s x) :
    Commute (p.loopAt r s) (p.loopAt r x) := by
  have H : Commute (between n (p.cut s.1) (p.cut s.2)) (between n (p.cut x.1) (p.cut x.2)) := by
    have a : s.1 < s.2 := by have := hs.1; omega
    have d : x.1 < x.2 := by have := hx.1; omega
    have i := p.ordered a
    have j := p.ordered d
    have k := p.le s.2
    have l := p.le x.2
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val i k,between_val j l]
    unfold crosses at nc
    have cases : s.2 ≤ x.1 ∨ x.2 ≤ s.1 ∨ (s.1 ≤ x.1 ∧ x.2 ≤ s.2) ∨
        (x.1 ≤ s.1 ∧ s.2 ≤ x.2) := by omega
    rcases cases with h|h|⟨h,t⟩|⟨h,t⟩
    · have := p.ordered.monotone h
      exact (Intervals.disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)).eq
    · have := p.ordered.monotone h
      exact (Intervals.disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)).symm.eq
    · have := p.ordered.monotone t
      exact (nested (strand_artin n) _ _ _ _ (by omega) (p.ordered.monotone h) (by omega)).eq
    · have := p.ordered.monotone t
      exact (nested (strand_artin n) _ _ _ _ (by omega) (p.ordered.monotone h) (by omega)).symm.eq
  exact H.map (projection r _)

variable {s x y : Diagonal}

def Corner (ρ : Representation ℂ (Ordered r n) V) (p : Packets n)
    (b : cocycles₁ (Rep.of ρ)) (i : Flag) (v : V) : Prop :=
  ∀ d ∈ i, ρ (p.loopAt r d) v - v = b (p.loopAt r d)

theorem FourForms.edge_pair (S : FourForms V r) (hr : 0 < r) (e : Edge s x y)
    (ss : Representation.IsSemisimpleRepresentation (ρ.comp (p.edge r e)))
    (b : cocycles₁ (Rep.of ρ)) :
    ∃ u v, Corner ρ p b {s,x} u ∧ Corner ρ p b {s,y} v ∧
      u-v = (S.form _ ss).value (restrict b (p.edge r e)) := by
  let g := p.loopAt r s
  let f := p.edge r e
  have cx := p.loop_commute r e.seam e.start e.left
  have cy := p.loop_commute r e.seam e.finish e.right
  have eq : (MulAut.conj g).toMonoidHom.comp f = f := by
    apply Four.hom_ext
    · change g * p.edge r e _ * g⁻¹ = p.edge r e _
      rw [(p.endpoints r e).1]
      exact mul_inv_eq_iff_eq_mul.mpr cx.eq
    · change g * p.edge r e _ * g⁻¹ = p.edge r e _
      rw [(p.endpoints r e).2]
      exact mul_inv_eq_iff_eq_mul.mpr cy.eq
  have comm (k) : g * f k = f k * g := mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun eq k)
  have lin (k) (v : V) : ρ g (ρ (f k) v) = ρ (f k) (ρ g v) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,comm]
  have aff (k) : ρ g (b (f k)) - b (f k) = ρ (f k) (b g) - b g := by
    have h := congrArg (fun t => b t) (comm k)
    rw [(mem_cocycles₁_iff b).mp b.2,(mem_cocycles₁_iff b).mp b.2] at h
    rw [← add_sub_cancel_right (ρ g _) (b g),h]
    abel
  let c := restrict b f
  obtain ⟨u,v,hu,hv,val⟩ := (S.form _ ss).primitives c
  have fixed : ρ g (u-v) = u-v := by
    rw [← val]
    exact S.flat _ _ ss ss (ρ g) lin c c ⟨b g,aff⟩ false true 1
  change ρ (p.edge r e (Four.zero r)) u - u = b (p.edge r e (Four.zero r)) at hu
  change ρ (p.edge r e (Four.one r)) v - v = b (p.edge r e (Four.one r)) at hv
  rw [(p.endpoints r e).1] at hu
  rw [(p.endpoints r e).2] at hv
  have a := adjusted b hr (p.periodic r s e.seam) cx u hu
  have d := adjusted b hr (p.periodic r s e.seam) cy v hv
  refine ⟨adjust b r g u,adjust b r g v,?_,?_,(adjust_sub (r := r) b u v fixed).trans val.symm⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact a.1
    · rw [Finset.mem_singleton.mp h]; exact a.2
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact d.1
    · rw [Finset.mem_singleton.mp h]; exact d.2

end CatLib.Frobenius.Hodge
