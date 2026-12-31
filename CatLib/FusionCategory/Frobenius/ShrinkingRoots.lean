/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:41:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AnalyticPoints
public import Mathlib.Analysis.Polynomial.CauchyBound

/-! # Limits of monic equations on shrinking paths -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Shrinking

open Filter Topology
open scoped unitInterval

variable {α : Type} {u : Ultrafilter α} {R S : Type} [CommRing R] [CommRing S]

open Polynomial
open scoped NNReal

theorem evaluation {f : α → R →+* ℂ} {g : R →+* ℂ} {z : α → ℂ} {a : ℂ}
    (h : ∀ b, Tendsto (fun i => f i b) (u : Filter α) (𝓝 (g b)))
    (hz : Tendsto z (u : Filter α) (𝓝 a)) (P : R[X]) :
    Tendsto (fun i => eval₂ (f i) (z i) P) (u : Filter α) (𝓝 (eval₂ g a P)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial n b => simp only [eval₂_monomial]; exact (h _).mul (hz.pow _)

theorem bounded_root {P : R[X]} (mon : P.Monic) {f : α → R →+* ℂ}
    {g : R →+* ℂ} (h : ∀ b, Tendsto (fun i => f i b) (u : Filter α) (𝓝 (g b)))
    {z : α → ℂ} (r : ∀ i, eval₂ (f i) (z i) P = 0) :
    ∃ a, Tendsto z (u : Filter α) (𝓝 a) ∧ (P.map g).IsRoot a := by
  let J := Finset.range P.natDegree
  let B := J.sup (fun j => ‖g (P.coeff j)‖₊) + 1
  have v : ∀ᶠ i in (u : Filter α), ∀ j ∈ J, ‖f i (P.coeff j)‖₊ < B :=
    (eventually_all_finset J).mpr fun j hj => (h _).nnnorm.eventually_lt_const
      ((Finset.le_sup (f := fun k => ‖g (P.coeff k)‖₊) hj).trans_lt (lt_add_one _))
  have mem : Metric.closedBall (0:ℂ) (↑(B+1) : ℝ) ∈ Ultrafilter.map z u := by
    change ∀ᶠ i in (u : Filter α), z i ∈ Metric.closedBall (0:ℂ) (↑(B+1) : ℝ)
    filter_upwards [v] with i s
    have l : (P.map (f i)).IsRoot (z i) := (eval_map _ _).trans (r i)
    have b := l.norm_lt_cauchyBound (mon.map _).ne_zero
    rw [Metric.mem_closedBall,dist_zero_right]
    change (↑‖z i‖₊ : ℝ) ≤ _
    apply NNReal.coe_le_coe.mpr
    apply b.le.trans
    rw [cauchyBound,(mon.map _).leadingCoeff,nnnorm_one,div_one,mon.natDegree_map]
    exact add_le_add_left (Finset.sup_le fun j hj => by rw [coeff_map]; exact (s j hj).le) _
  obtain ⟨a,_,ha⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ mem
  refine ⟨a,ha,?_⟩
  rw [IsRoot,eval_map]
  exact tendsto_nhds_unique_of_eventuallyEq (evaluation h (z := z) ha P)
    tendsto_const_nhds (Eventually.of_forall r)

theorem same_limit (z : α → I → ℂ) (cont : ∀ i, Continuous (z i))
    {T : Set ℂ} (finite : T.Finite)
    (h : ∀ t : α → I, ∃ a, Tendsto (fun i => z i (t i)) (u : Filter α) (𝓝 a) ∧ a ∈ T) :
    ∃ a, ∀ t : α → I, Tendsto (fun i => z i (t i)) (u : Filter α) (𝓝 a) := by
  choose a tend mem using h
  let o : α → I := fun _ => 0
  refine ⟨a o,fun t => ?_⟩
  suffices a o = a t from this.symm ▸ tend t
  by_contra ne
  let d (y : ℂ) := dist (a o) y
  obtain ⟨b,⟨lo,hi⟩,out⟩ := (Set.Ioo_infinite (dist_pos.mpr ne)).exists_notMem_finite
    (finite.image d)
  have l := (tendsto_const_nhds.dist (tend o)).eventually_lt_const
    (show dist (a o) (a o) < b by simpa)
  have r := (tendsto_const_nhds.dist (tend t)).eventually_const_lt hi
  have e : ∀ᶠ i in (u : Filter α), ∃ x, d (z i x) = b := by
    filter_upwards [l,r] with i h₁ h₂
    exact intermediate_value_univ (o i) (t i) (continuous_const.dist (cont i)) ⟨h₁.le,h₂.le⟩
  have u' : ∃ s : α → I, ∀ᶠ i in (u : Filter α), d (z i (s i)) = b :=
    ⟨fun i => if h : ∃ x, d (z i x) = b then h.choose else 0,
      e.mono fun i hi => by simpa only [hi,dite_true] using hi.choose_spec⟩
  obtain ⟨s,hs⟩ := u'
  exact out ⟨_,mem s,tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.dist (tend s)) tendsto_const_nhds hs⟩

end Shrinking

end CatLib.Frobenius.External.Companion.Specialization
