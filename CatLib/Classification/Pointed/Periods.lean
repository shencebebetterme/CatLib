/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:15:53 +08:00
-/
module

public import CatLib.Classification.Pointed.Third
public import CatLib.GroupTheory.IndicatorConjugation

/-! # Detecting low-order associators by their periods

The exponent of the group suffices as one common period. On the Klein
group this amounts to three separate cyclic restrictions. The criterion
applies to cocycles with arbitrary unit constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed

open GroupIndicator

theorem Klein.factor_two {ω : Klein → Klein → Klein → ℂˣ}
    (u : IsNormalizedAssociator ω) (x : Klein) :
    factor ω x (↑(2 : ℕ)) = ω x x x := by
  rw [factor_nat]
  simp [Finset.prod_range_succ,u.middle]

namespace Shape

/-- Exponent of the finite group. -/
def period : Shape → ℕ
  | cyclicTwo | kleinFour => 2
  | cyclicThree => 3
  | cyclicFour => 4
  | cyclicFive => 5

instance (s : Shape) : NeZero s.period := by constructor; cases s <;> decide

theorem pow_period (s : Shape) : ∀ x : s.G, x ^ s.period = 1 := by
  cases s <;> decide +kernel

private theorem cyclic_complete {n : ℕ} [NeZero n]
    {ω η : Cyclic n → Cyclic n → Cyclic n → ℂˣ}
    (h : IsAssociatorCocycle ω) (u : IsNormalizedAssociator ω)
    (h' : IsAssociatorCocycle η) (u' : IsNormalizedAssociator η)
    (w : ∀ g, factor ω g n = factor η g n) :
    AssociatorCohomologous ω η := by
  apply (h.cohomologous_iff_factor u h' u' (Cyclic.gen n)
    (fun x => ⟨_, Cyclic.gen_pow_val x⟩)).mpr
  rw [Cyclic.order_gen]
  exact w _

private theorem normalized_complete (s : Shape) {ω η : s.G → s.G → s.G → ℂˣ}
    (h : IsAssociatorCocycle ω) (u : IsNormalizedAssociator ω)
    (h' : IsAssociatorCocycle η) (u' : IsNormalizedAssociator η)
    (w : ∀ g, factor ω g s.period = factor η g s.period) :
    AssociatorCohomologous ω η := by
  cases s
  · exact cyclic_complete (n := 2) h u h' u' w
  · exact cyclic_complete (n := 3) h u h' u' w
  · exact cyclic_complete (n := 4) h u h' u' w
  · exact (Klein.cohomologous_iff h u Klein.roots h' u').mpr fun x =>
      (Klein.factor_two u x).symm.trans ((w x).trans (Klein.factor_two u' x))
  · exact cyclic_complete (n := 5) h u h' u' w

/-- A complete invariant of the third cohomology class with a fixed
identification of the group of simples. -/
theorem class_eq_iff_period (s : Shape) {ω η : s.G → s.G → s.G → ℂˣ}
    (h : IsAssociatorCocycle ω) (h' : IsAssociatorCocycle η) :
    h.cohomologyClass = h'.cohomologyClass ↔
      ∀ g, factor ω g s.period = factor η g s.period := by
  constructor
  · intro e g
    exact ((h.cohomologyClass_eq_iff h').mp e).factor_eq g (s.pow_period g)
  · intro e
    obtain ⟨v,hv,nv,h₁⟩ := h.exists_normalized
    obtain ⟨w,hw,nw,h₂⟩ := h'.exists_normalized
    rw [(h.cohomologyClass_eq_iff hv).mpr h₁,(h'.cohomologyClass_eq_iff hw).mpr h₂]
    exact (hv.cohomologyClass_eq_iff hw).mpr (s.normalized_complete hv nv hw nw fun g =>
      (h₁.factor_eq g (s.pow_period g)).symm.trans ((e g).trans (h₂.factor_eq g (s.pow_period g))))

def cyclicRestriction {n : ℕ} (a : ZMod n) (g : Cyclic n) : ZMod n :=
  (g.toAdd.val * g.toAdd.val) • a

def restriction : (s : Shape) → s.Third → s.G → ZMod s.period
  | cyclicTwo => cyclicRestriction (n := 2)
  | cyclicThree => cyclicRestriction (n := 3)
  | cyclicFour => cyclicRestriction (n := 4)
  | kleinFour => Klein.restriction
  | cyclicFive => cyclicRestriction (n := 5)

theorem factor_eq (s : Shape) (a : s.Third) (x : s.G) :
    factor (s.associator a) x s.period = root (s.restriction a x) := by
  cases s
  · exact Cyclic.period (n := 2) a x
  · exact Cyclic.period (n := 3) a x
  · exact Cyclic.period (n := 4) a x
  · exact (Klein.factor_two (Klein.normalized a) x).trans (Klein.diag a x)
  · exact Cyclic.period (n := 5) a x

end Shape
end CatLib.LowRankPointed
