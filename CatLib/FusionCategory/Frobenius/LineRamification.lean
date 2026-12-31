/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:34:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineRootCharts

/-! # Divisor tests on tame Kummer charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


/-- No inertia remains at the marked section after adjoining the root. -/
def Kummer (k : Type) [Field k] [Algebra k N] (ρ : G →* RingAut N) (y : N) : Prop :=
  ∀ U : ValuationSubring N, (∀ a, algebraMap k N a ∈ U) → U.valuation y < 1 →
    Distinct (ρ.comp (keeps ρ (pt y)).subtype) U

/-- The finite layer contains enough Kummer roots at the three punctures. -/
structure Layer (V : ValuationSubring k) (W : ValuationSubring N) (ρ : G →* RingAut N)
    (x : N) : Prop where
  gal : Over ρ (fixedField k (pt x))
  tr : Transcendental k x
  gauss : Gauss V W (pt x)
  vertical : Distinct ρ W
  unram : ∀ U : ValuationSubring N, (∀ a, algebraMap k N a ∈ U) →
    U.valuation x = 1 → U.valuation (1-x) = 1 → Distinct ρ U
  tame : ∀ t, Coord x t → ∃ (m : ℕ) (y : N), 0 < m ∧ y ^ m = t ∧ Kummer k ρ y

namespace Layer

variable [Finite G] (h : Layer V W ρ x)
include h

theorem tests (c : Coord x t) (pos : 0 < m) (root : y ^ m = t) (hor : Kummer k ρ y) :
    Tests V (pt y) (ρ.comp (keeps ρ (pt y)).subtype) (chart V y t) (away V m) W := by
  have e := c.trans h.tr
  have v := c.gauss h.gauss
  have eq : pt y ^ m = pt t := funext fun _ => root
  have g : Over ρ (fixedField k (pt t)) := by rw [← c.field]; exact h.gal
  have i : AlgebraicIndependent k (pt y) :=
    roots_independent pos (by rw [eq]; exact ind e)
  refine ⟨g.parameters ?_,i,chart_params e root pos V,
    Gauss.roots (by rw [eq]; exact v) pos,?_,Diagonal.distinct_sub h.vertical _,
    fun q pr nd => ?_⟩
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    change t ∈ fixedField k (pt y)
    rw [← root]
    exact pow_mem (adjoin k y) _
  · rw [value_away root]
    exact unit_val (sub_gauss v)
  obtain ⟨U,d⟩ := divisor_exists i pr
  have sc (a) : algebraMap k N a ∈ U := by rw [← aeval_C (pt y) a]; exact d.mem _
  refine ⟨U,d,?_⟩
  by_cases a : q ∣ X ()
  · exact hor U sc (by simpa only [aeval_X,pt] using (d.small _).mpr a)
  have at_y : U.valuation y = 1 := by simpa only [aeval_X,pt] using d.unit a
  have at_t : U.valuation t = 1 := by rw [← root,map_pow,at_y,one_pow]
  have at_d : U.valuation (1-t) = 1 := by
    rw [← value_away root V,← evaluate_map]
    exact d.unit nd
  obtain ⟨s,b⟩ := c.open_val at_t at_d
  exact Diagonal.distinct_sub (h.unram U sc s b) _

variable [Infinite k] [Infinite (ResidueField V)]

theorem chart_at (c : Coord x t) (mem : u ∈ chart V t t)
    (un : W.valuation u = 1) (reg : x*u ∈ chart V t t) :
    IntegralChart V W ρ (pt x) (chart V t t) u := by
  obtain ⟨m,y,pos,root,hor⟩ := h.tame t c
  have g : Over ρ (fixedField k (pt t)) := by rw [← c.field]; exact h.gal
  exact chart_of_roots pos h.gal.constants
    (fun _ => by change y ^ m ∈ invariants ρ; rw [root]; exact (g.fixed _).mpr (adjoin _ _))
    (h.tests c pos root hor) (chart_sub root _) (chart_int root pos _)
    (chart_fixed g _) (scalar_mem _ _ _) mem un (fun _ => reg)

end Layer

theorem Layer.covered [Finite G] [Infinite k] [Infinite (ResidueField V)] (h : Layer V W ρ x) :
    Covered V W ρ (pt x) := by
  refine ⟨h.gal,ind h.tr,h.gauss,h.vertical,fun U sc r a b => ?_⟩
  by_cases q : U.valuation x ≤ 1
  · have m := (U.valuation_le_one_iff x).mp q
    have s : 1 ≤ U.valuation 1 * U.valuation r := by rw [map_one,one_mul]; exact a
    by_cases e : U.valuation (1-x) = 1
    · exact ⟨_,1,h.chart_at .zero (one_mem _) (map_one _) (by
        rw [mul_one]; exact coord_mem _ _ _),chart_below sc m e,s⟩
    have z : U.valuation x = 1 := q.eq_of_not_lt fun l => e (U.valuation.map_one_sub_of_lt l)
    refine ⟨_,1,h.chart_at .one (one_mem _) (map_one _) ?_,
      chart_below sc (U.sub_mem U.one_mem m) (by simpa using z),s⟩
    rw [mul_one]
    simpa using (chart V (1-x) (1-x)).sub_mem (one_mem _) (coord_mem V (1-x) (1-x))
  have lt := lt_of_not_ge q
  have sm : U.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ lt
  have nz : x ≠ 0 := U.valuation.ne_zero_iff.mp (zero_lt_one.trans lt).ne'
  refine ⟨_,x⁻¹,h.chart_at .infinity (coord_mem _ _ _) (unit_val (inv_gauss h.gauss))
    (by rw [mul_inv_cancel₀ nz]; exact one_mem _),
    chart_below sc ((U.valuation_le_one_iff _).mp sm.le)
      (U.valuation.map_one_sub_of_lt sm),?_⟩
  rw [map_inv₀,le_inv_mul_iff₀ (zero_lt_one.trans lt),mul_one]
  exact b ()

theorem Layer.stable [Finite G] [IsAlgClosed k] [Infinite (ResidueField V)]
    (h : Layer V W ρ x) (cof : Cofinal V) : Stable ρ W.toSubring :=
  h.covered.stable cof

theorem Layer.free [Finite G] [Infinite k] [Infinite (ResidueField V)]
    (h : Layer V W ρ x) (c : Coord x t) (pos : 0 < m) (root : y ^ m = t) (hor : Kummer k ρ y) :
    UnramifiedAt (ρ.comp (keeps ρ (pt y)).subtype) (integralRing (chart V y t)) :=
  (h.tests c pos root hor).free

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
