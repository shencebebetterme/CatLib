/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:58:18 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Large
public import CatLib.Classification.RankFive.Involution.Zero
public import CatLib.Classification.RankFive.Involution.Exceptional

/-!
# The two irrational rules of the mixed involution

The rotation bounds finish the three small-codegree cases. In codegree
three the fixed dimension is two, allowing the exact trace to replace
a conductor computation. At the exceptional codegree-eight parameters,
the trace gap is at least the reciprocal-dimension gap. Compare
S. Palcoux, *Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §10, pp. 19–20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit.Orbit.TraceBounds
open CategoryTheory FusionTable
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} {q : Orbit o} {a b : ℝ} (h : q.TraceBounds a b)
local notation "D" => fusionGlobalFPDim (C := C) ℂ
set_option quotPrecheck false
local notation "P" => o.parameters

include h

theorem zero_rule (pu : IsPseudoUnitary C) (z : q.u = 0) :
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) := by
  obtain ⟨_,f3,_,_,_⟩ := q.zero_profile z
  obtain ⟨Z,_,w,_⟩ := q.zero_dimensions z
  have n := (q.zero_parameter pu z).2
  have w0 : 1 < o.w := o.moving_large
  have gt : ((P).n : ℝ) < o.w := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ o.w by linarith)
    nlinarith only [w]
  have six : 6 < o.w := lt_of_le_of_lt (by exact_mod_cast
    (show 6 ≤ (P).n by omega)) gt
  have mass : D = 6 + 2 * o.w^2 := by
    rw [o.total]
    change 2 + o.z^2 + 2*o.w^2 = _
    rw [Z]
    ring
  have large : 78 < D := by nlinarith only [mass,six]
  have good : (P).n < 12 ∧ (P).dualSwap = false := by
    by_contra! bad
    have val : weight a b o.w o.z D < 1/10 := by
      rw [weight,Z,div_lt_iff₀ (by linarith : 0 < D)]
      by_cases small : (P).n < 12
      · rw [h.swap (by simpa using bad small)]
        linarith only [large,h.fixed.2]
      have t : 12 < o.w :=
        lt_of_le_of_lt (by exact_mod_cast not_lt.mp small) gt
      nlinarith only [mass,t,h.fixed.2,mul_le_mul_of_nonneg_right h.moving.2
        (show 0 ≤ o.w by linarith only [t])]
    have e := h.gamma_odd (by rw [f3]; decide)
    have x := q.delta_eq
    rw [f3] at e x
    push_cast at e x
    have bound := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 78) large
    rcases h.joint.first with r|r <;> linarith only [r,e,x,bound,val]
  exact q.izumi_rule pu z good.1 good.2

theorem five_rule (pu : IsPseudoUnitary C) (u : q.u = 1 ∨ q.u = -1) (v : q.v = -q.u) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) := by
  rcases q.small_alternatives 1 2 (.inl ⟨rfl,rfl⟩) u (by simpa using v) pu with ⟨a,m⟩|big
  · exact q.adjoint_rule a v m
  have f5 : q.f = 5 := (q.small_values 1 2 (.inl ⟨rfl,rfl⟩) u (by simpa using v)).1
  have e := h.gamma_odd (by rw [f5]; decide)
  have x := q.delta_eq
  rw [f5] at e x
  push_cast at e x
  have bound := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 320) big
  have val : weight a b o.w o.z D < 1/8 := by nlinarith only [h.norm,bound]
  rcases h.joint.first with r|r <;> linarith only [r,e,x,bound,val]

private theorem exceptional_impossible (pu : IsPseudoUnitary C)
    (u : q.u = -1) (v : q.v = -2*q.u) (m : (P).m = 2) : False := by
  obtain ⟨z,z',mass,mass',norm⟩ := q.exceptional u v m
  have f8 : q.f = 8 := (q.small_values 2 1 (.inr ⟨rfl,rfl⟩) (.inr u) (by simpa using v)).1
  have sq : 8*q.delta^2 = 1 := by rw [q.delta_sq,f8,norm]; norm_num
  have gap : 7/20 < q.delta := by nlinarith only [sq,q.delta_pos pu]
  have eval (x y r : ℝ) (hr : 0 < r) (e : y = x-1) (d : r = 16*x) :
      weight a b x y r = (a+b)/16 + (2-b)*(1/r) := by
    rw [weight,e]
    field_simp
    rw [d]
    ring
  have val : q.gamma a b = (2-b) * q.delta := by
    rw [gamma,eval _ _ _ q.otherD_pos z' mass',
      eval _ _ _ (fusionGlobalFPDim_pos (C := C)) z mass,delta]
    ring
  have lo : q.delta ≤ q.gamma a b := by
    nlinarith only [val,h.fixed.2,q.delta_pos pu]
  rcases h.joint.boundary with r|r|r <;> linarith only [r,sq,gap,lo]

theorem not_eight (pu : IsPseudoUnitary C)
    (u : q.u = 1 ∨ q.u = -1) (v : q.v = -2*q.u) : False := by
  rcases q.small_alternatives 2 1 (.inr ⟨rfl,rfl⟩) u (by simpa using v) pu with ⟨e,m⟩|big
  · exact h.exceptional_impossible pu e v m
  have f8 : q.f = 8 := (q.small_values 2 1 (.inr ⟨rfl,rfl⟩) u (by simpa using v)).1
  have x := q.delta_eq
  have e := q.gamma_eq a b
  have r := h.rational_bound
  rw [f8] at x r e
  push_cast at x r e
  have bound := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 320) big
  have rat : (2 + a*q.u + b*q.v)/8 < 4/5 := by nlinarith only [r]
  have val : weight a b o.w o.z D < 1/8 := by nlinarith only [bound,h.norm]
  have gap : 9/25 < q.delta := by linarith only [bound,x]
  rcases h.joint.second with weak|five
  · nlinarith only [weak,gap]
  · linarith only [gap,rat,val,five,e]

/-- Exactly the adjoint SU(2) level-eight and Izumi equivariantization
tables survive the joint inequalities. -/
theorem classification (pu : IsPseudoUnitary C) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ∨
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) := by
  rcases h.small_rows pu with zero|⟨u,v|v⟩
  · exact .inr (h.zero_rule pu zero)
  · exact .inl (h.five_rule pu u v)
  · exact (h.not_eight pu u v).elim

end CatLib.RankFive.InvolutionOrbit.Orbit.TraceBounds
