/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:43:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveChamber
import Mathlib.Tactic.FinCases

/-! # Detection by three curves in any five-packet subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Packets
open Sphere Disk.Cuts External External.Chord External.AffineImage Polygon Boundary groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} (p : Packets n)

theorem agree_on_pair {G : Type} [Group G] (f t : Ordered r 4 →* G)
    (a : f (Four.zero r) = t (Four.zero r)) (b : f (Four.one r) = t (Four.one r)) :
    ∀ g, f g = t g := by
  have h : ⊤ ≤ f.eqLocus t := by
    rw [← Four.generate,Subgroup.closure_le]
    rintro _ (rfl|rfl|no)
    · exact a
    · exact b
    exact no.elim
  exact fun g => h (Subgroup.mem_top g)

theorem contract_cocycle (hr : 0 < r)
    (B : Rep.{0} ℂ (p.group r)) [FiniteDimensional ℂ B] (irr : B.ρ.IsIrreducible)
    (b : cocycles₁ B) (bad : H1π B b ≠ 0) :
    ∃ q : Ordered r 5 →* Image b, Function.Surjective q ∧
      (∀ d : Diagonal, diagonal d → q (Five.chart.loopAt r d) = send b (p.step r d)) ∧
      ∀ {s x y} (e : Edge s x y) (g : Ordered r 4),
        q (Five.chart.edge r e g) = send b (p.curve r e g) := by
  have nt : ¬ ∀ g v, B.ρ g v = v := by
    intro h
    apply bad
    apply global_of_edges B b 0
    intro i j ij
    obtain ⟨i,rfl⟩ := p.positions.surjective i
    obtain ⟨j,rfl⟩ := p.positions.surjective j
    let g := Chord.edge n r (p.positions i) (p.positions j)
    have e : g ^ r = 1 := period p.positions (MonoidHom.id _) p.active_ok
      (p.positions.lt_iff_lt.mp ij)
    have mul (k : ℕ) : b (g ^ k) = (k : ℂ) • b g := by
      induction k with
      | zero => simp [cocycles₁_map_one]
      | succ k ih =>
        rw [pow_succ',(mem_cocycles₁_iff b).mp b.2,h,ih,Nat.cast_succ,add_smul,one_smul]
    have a := mul r
    rw [e,cocycles₁_map_one] at a
    unfold Solves
    rw [h,sub_self]
    exact ((smul_eq_zero.mp a.symm).resolve_left (Nat.cast_ne_zero.mpr hr.ne')).symm
  obtain ⟨q,sur,eq⟩ := contract p.positions (send b) p.active_ok (onto b) (central b irr nt bad)
  refine ⟨q,sur,eq,?_⟩
  intro s x y e
  apply agree_on_pair (q.comp (Five.chart.edge r e)) ((send b).comp (p.curve r e))
  · exact (congrArg q (Five.chart.endpoints r e).1).trans
      ((eq x e.start).trans (congrArg (send b) (p.curve_ends r e).1.symm))
  exact (congrArg q (Five.chart.endpoints r e).2).trans
    ((eq y e.finish).trans (congrArg (send b) (p.curve_ends r e).2.symm))

def three (r : ℕ) : Fin 3 → (Ordered r 4 →* p.group r) :=
  ![p.curve r side0,p.curve r side1,p.curve r side3]

theorem three_joint (hr : 0 < r) (five : FiveChamber r)
    (B : Rep.{0} ℂ (p.group r)) [FiniteDimensional ℂ B] (ss : B.ρ.IsSemisimpleRepresentation) :
    JointOn (p.three r) B := by
  apply joint_of_irreducible _ _ B ss
  intro C _ irr b hb
  by_contra bad
  obtain ⟨q,sur,_,eq⟩ := p.contract_cocycle hr C irr b bad
  apply bad
  apply detect b irr five.joint q sur
  intro j
  obtain ⟨v,hv⟩ := hb j
  refine ⟨v,fun t => ?_⟩
  have a : q (Five.curves r j t) = send b (p.three r j t) := by
    fin_cases j
    · exact eq side0 t
    · exact eq side1 t
    exact eq side3 t
  rw [a,send_apply,← hv t,sub_sub_cancel]

end CatLib.Frobenius.Hodge.Packets
