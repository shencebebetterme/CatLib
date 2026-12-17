/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:06:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonFold
public import CatLib.FusionCategory.Frobenius.FiveChamber

/-! # The two remaining twist values in a five-point chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Five
open Hodge Hodge.Polygon Sphere Chord AffineImage groupCohomology
open Pentagon (Diagram)
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {r : ℕ} {G : Type} [Group G]

theorem chart_top (r : ℕ) : chart.group r = ⊤ := by
  have e : chart.active = Finset.Icc 1 5 := Finset.eq_of_subset_of_card_le chart.active_ok (by
    rw [Hodge.Packets.active,Finset.card_image_of_injective _ chart.ordered.injective,
      Finset.card_univ,Fintype.card_fin,Nat.card_Icc])
  rw [Hodge.Packets.group,e,orderedMoving_top]

theorem chart_diagram (f : Ordered r 5 →* G) (surj : Function.Surjective f)
    (center : ∀ z : G, (∀ g, Commute g z) → z = 1) :
    ∃ p : Diagram G, p.Generates ∧
      p.a = f (chart.loopAt r P) ∧ p.b = f (chart.loopAt r T) ∧
      p.c = f (chart.loopAt r S₀) ∧ p.d = f (chart.loopAt r R) ∧ p.e = f (chart.loopAt r Q) := by
  let q := f.comp (chart.group r).subtype
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨g,rfl⟩ := surj x
    exact ⟨⟨g,by rw [chart_top]; trivial⟩,rfl⟩
  let p := polygon chart.positions q chart.active_ok onto center
  have value (d) (hd : Hodge.diagonal d) : q (chart.step r d) = f (chart.loopAt r d) :=
    congrArg f (chart.step_val r d hd)
  refine ⟨p,?_,value P side0.start,value T side3.start,value S₀ side3.finish,
    value R side1.start,value Q side0.finish⟩
  intro H a b c d e
  apply diagonal_spans chart.positions q chart.active_ok onto center H
  intro i j h
  rcases enumerate h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

def FoldAt (F : Diagonal → G) (x y : Diagonal) : Prop :=
  ∀ d, Hodge.diagonal d → d ≠ x →
    (crosses x d → F d = F y) ∧ (¬ crosses x d → F d = 1)

def HasFold (F : Diagonal → G) : Prop :=
  ∃ s x y, Edge s x y ∧ FoldAt F x y

theorem list_diagonals (d : Diagonal) (h : Hodge.diagonal d) :
    d = P ∨ d = T ∨ d = S₀ ∨ d = R ∨ d = Q := by
  obtain ⟨i,j⟩ := d
  rcases enumerate h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [P,Q,R,S₀,T]

theorem folded_chart (F : Diagonal → G)
    (h : (F P = 1 ∧ F T = 1 ∧ F S₀ = F Q) ∨
         (F T = 1 ∧ F S₀ = 1 ∧ F R = F P) ∨
         (F S₀ = 1 ∧ F R = 1 ∧ F Q = F T) ∨
         (F R = 1 ∧ F Q = 1 ∧ F P = F S₀) ∨
         (F Q = 1 ∧ F P = 1 ∧ F T = F R)) : HasFold F := by
  rcases h with h|h|h|h|h
  case' inl => refine ⟨_,_,_,side1,?_⟩
  case' inr.inl =>
    refine ⟨T,Q,R,⟨side1.seam,side1.finish,side1.start,by unfold crosses; decide,side1.right,side1.left⟩,?_⟩
  case' inr.inr.inl => refine ⟨_,_,_,side0,?_⟩
  case' inr.inr.inr.inl => refine ⟨_,_,_,side4,?_⟩
  case' inr.inr.inr.inr =>
    refine ⟨P,S₀,R,⟨side2.seam,side2.finish,side2.start,by unfold crosses; decide,side2.right,side2.left⟩,?_⟩
  all_goals
    intro d hd ne
    rcases list_diagonals d hd with rfl|rfl|rfl|rfl|rfl <;>
      (first
        | exact (ne rfl).elim
        | exact ⟨fun _ => by first | rfl | exact h.2.2 | exact h.2.2.symm,
            fun a => (a (by unfold crosses; decide)).elim⟩
        | exact ⟨fun a => False.elim ((by unfold crosses; decide : ¬ crosses _ _) a),
            fun _ => by first | exact h.1 | exact h.2.1⟩)

theorem fold_of_sensitive (f : Ordered r 5 →* G) (surj : Function.Surjective f)
    (center : ∀ z : G, (∀ g, Commute g z) → z = 1)
    (sens : ∀ d, Hodge.diagonal d → Diagram.Sensitive (f (chart.loopAt r d)))
    (miss : ∃ d, Hodge.diagonal d ∧ f (chart.loopAt r d) = 1) :
    HasFold (fun d => f (chart.loopAt r d)) := by
  obtain ⟨p,gen,ha,hb,hc,hd,he⟩ := chart_diagram f surj center
  apply folded_chart
  rw [← ha,← hb,← hc,← hd,← he]
  apply p.fold gen center
  · rw [ha]; exact sens _ side0.start
  · rw [hb]; exact sens _ side3.start
  · rw [hc]; exact sens _ side3.finish
  · rw [hd]; exact sens _ side1.start
  · rw [he]; exact sens _ side0.finish
  obtain ⟨d,h,v⟩ := miss
  rw [ha,hb,hc,hd,he]
  rcases list_diagonals d h with rfl|rfl|rfl|rfl|rfl
  · exact .inl v
  · exact .inr (.inl v)
  · exact .inr (.inr (.inl v))
  · exact .inr (.inr (.inr (.inl v)))
  exact .inr (.inr (.inr (.inr v)))

theorem fold_cocycle {B : Rep.{0} ℂ (Ordered r 5)} [FiniteDimensional ℂ B]
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (b : cocycles₁ B) (bad : H1π B b ≠ 0)
    (miss : ∃ d, Hodge.diagonal d ∧ B.ρ (chart.loopAt r d) = 1) :
    HasFold (fun d => send b (chart.loopAt r d)) := by
  have fixed (d) (hd : Hodge.diagonal d) := finite_fixed b
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,chart.periodic r d hd⟩)
  have van (d) (hd : Hodge.diagonal d) (id : B.ρ (chart.loopAt r d) = 1) :
      send b (chart.loopAt r d) = 1 := by
    obtain ⟨x,hx⟩ := fixed d hd
    apply send_one b
    intro y
    have e := difference b (chart.loopAt r d) y x
    rw [id,Module.End.one_apply,hx] at e
    exact sub_left_inj.mp e
  have nt : ¬ ∀ g v, B.ρ g v = v := by
    intro t
    have all := generate (send b).ker (by
      intro d hd
      apply van _ _ (LinearMap.ext (t _))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl|rfl <;> unfold Hodge.diagonal <;> decide)
    apply bad
    apply (H1π_eq_zero_iff b).mpr
    refine ⟨0,funext fun g => ?_⟩
    have h : send b g = 1 := all (Subgroup.mem_top g)
    have u := send_apply b g 0
    rw [h,map_one,Equiv.Perm.one_apply,map_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at u
    simp [u]
  have center := central b irr nt bad
  have sens (d) (h : Hodge.diagonal d) : Diagram.Sensitive (send b (chart.loopAt r d)) := by
    obtain ⟨x,hx⟩ := fixed d h
    exact fun M _ ne c => centralizer_fixed b irr bad M ne _ c x hx
  obtain ⟨d,h,t⟩ := miss
  exact fold_of_sensitive (send b) (onto b) center sens ⟨d,h,van d h t⟩

end CatLib.Frobenius.External.Five
