/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 09:12:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FoldedChart
public import CatLib.FusionCategory.Frobenius.FoldedEdges

/-! # Two primitives suffice when the pentagon folds -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Five
open Hodge Sphere Boundary groupCohomology Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {r : ℕ} {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Ordered r 5) V} {b : cocycles₁ (Rep.of ρ)}
    {q : Ordered r 5 →* G} {L : End ℂ V}

namespace Factors
open scoped Classical

variable (a : Factors ρ b q L) (S : FourForms V r) (ss : EdgeSemisimple ρ chart)

theorem common_edge {s x y} (e : Edge s x y) (w : V)
    (hx : ρ (chart.loopAt r x) w - w = b (chart.loopAt r x))
    (hy : ρ (chart.loopAt r y) w - w = b (chart.loopAt r y)) :
    w - w = (S.form _ (ss e)).value (restrict b (chart.edge r e)) := by
  have van : TrivialAlong b (chart.edge r e) := by
    have le : ⊤ ≤ (TwistQuotient.fixesNegative b w).comap (chart.edge r e) := by
      rw [← Four.generate,Subgroup.closure_le]
      rintro _ (rfl|rfl|h)
      · change chart.edge r e (Four.zero r) ∈ TwistQuotient.fixesNegative b w
        rw [(chart.endpoints r e).1]
        exact hx
      · change chart.edge r e (Four.one r) ∈ TwistQuotient.fixesNegative b w
        rw [(chart.endpoints r e).2]
        exact hy
      exact h.elim
    exact ⟨w,fun g => le (Subgroup.mem_top g)⟩
  exact (sub_self w).trans ((S.form _ (ss e)).exact_zero (restrict b (chart.edge r e))
    ((trivialAlong_iff b (chart.edge r e)).mp van) false true 1).symm

include a

theorem primitive {g h} (eq : q g = q h) (v : V) (hv : ρ g v - v = b g) :
    ρ h (L v) - L v = b h := by
  rw [← a.linear eq,← map_sub,hv,a.shift eq]

theorem solve (hr : 0 < r) (h : HasFold (fun d => q (chart.loopAt r d))) :
    ∃ u, Primitives S ρ chart ss b u := by
  obtain ⟨s,x,y,e,t⟩ := h
  obtain ⟨u,v,hu,hv,diff⟩ := S.edge_pair (ρ := ρ) (p := chart) hr e (ss e) b
  let w (i : Flag) := if x ∈ i then L u else L v
  have valid (k i) (hi : Hodge.diagonal i) (nc : ¬ crosses k i) :
      ρ (chart.loopAt r i) (w {k,i}) - w {k,i} = b (chart.loopAt r i) := by
    by_cases xi : x = i
    · subst i
      simp only [w,Finset.mem_insert,Finset.mem_singleton,or_true,ite_true]
      exact a.primitive rfl u (hu x (by simp))
    by_cases c : crosses x i
    · have xk : x ≠ k := fun h => nc (h ▸ c)
      simp only [w,Finset.mem_insert,Finset.mem_singleton,xk,xi,or_false,ite_false]
      exact a.primitive ((t i hi (Ne.symm xi)).1 c).symm v (hv y (by simp))
    have id : q 1 = q (chart.loopAt r i) := (map_one q).trans ((t i hi (Ne.symm xi)).2 c).symm
    have all (z : V) : ρ 1 z - z = b 1 := by rw [map_one,End.one_apply,sub_self,cocycles₁_map_one]
    unfold w
    split
    · exact a.primitive id u (all u)
    exact a.primitive id v (all v)
  refine ⟨w,?_⟩
  intro k i j f
  have vi := valid k i f.start f.left
  have vj := valid k j f.finish f.right
  refine ⟨vi,vj,?_⟩
  by_cases xi : x = i
  · subst i
    have xk : x ≠ k := fun h => f.right (h ▸ f.alternate)
    have xj : x ≠ j := by
      intro h
      subst j
      simpa [crosses] using f.alternate
    simp only [w,Finset.mem_insert,Finset.mem_singleton,xk,xj,or_false,or_true,ite_true,ite_false]
    rw [← map_sub,diff]
    exact a.same S ss e f rfl ((t j f.finish xj.symm).1 f.alternate).symm
  by_cases xj : x = j
  · subst j
    have c : crosses x i := Or.symm f.alternate
    have xk : x ≠ k := fun h => f.left (h ▸ c)
    simp only [w,Finset.mem_insert,Finset.mem_singleton,xk,xi,or_false,or_true,ite_true,ite_false]
    rw [← neg_sub,← map_sub,diff]
    exact a.opposite S ss e f rfl ((t i f.start (Ne.symm xi)).1 c).symm
  have eq : w {k,i} = w {k,j} := by simp only [w,Finset.mem_insert,Finset.mem_singleton,xi,xj]
  rw [eq] at vi ⊢
  exact common_edge S ss f _ vi vj

end Factors
end CatLib.Frobenius.External.Five
