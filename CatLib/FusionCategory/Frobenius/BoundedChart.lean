/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:54:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralPieces
public import CatLib.FusionCategory.Frobenius.IntegralGrowth

/-! # An arrangement chart dominated by a prescribed valuation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

variable {E N B : Type} [Field N] [CommRing B] [Fintype E] [Nonempty E]

theorem ordered_choice {T : Type} [LinearOrder T] (v : E → T) :
    ∃ (i : Choice E) (d : E), (∀ s : Block E, ∀ b ∈ s.val, v (i s).val ≤ v b) ∧
      ∀ b, ∃ s, (i s).val = b ∧ d ∈ s.val := by
  obtain ⟨d,_,w⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  have select (s : Block E) : ∃ c : s.val, (∀ b ∈ s.val, v c.val ≤ v b) ∧
      (∀ b ∈ s.val, b ≠ d → c.val ≠ d) := by
    let t := Finset.univ.filter fun b => b ∈ s.val ∧ b ≠ d
    have m (b) : b ∈ t ↔ b ∈ s.val ∧ b ≠ d := by simp [t]
    by_cases h : t.Nonempty
    · obtain ⟨b,u,e⟩ := t.exists_min_image v h
      refine ⟨⟨b,((m b).mp u).1⟩,fun a ha => ?_,fun _ _ _ => ((m b).mp u).2⟩
      by_cases o : a = d
      · subst a; exact w b (Finset.mem_univ _)
      exact e a ((m a).mpr ⟨ha,o⟩)
    have l (b) (a : b ∈ s.val) : b = d := by_contradiction fun n => h ⟨b,(m b).mpr ⟨a,n⟩⟩
    obtain ⟨a,e⟩ := s.2
    refine ⟨⟨d,(l a e) ▸ e⟩,fun b hb => ?_,fun b hb o => (o (l b hb)).elim⟩
    rw [l b hb]
  choose i hi u using select
  refine ⟨i,d,hi,fun b => ?_⟩
  let s : Block E := ⟨{b,d},by simp⟩
  refine ⟨s,?_,by simp [s]⟩
  rcases (show (i s).val = b ∨ (i s).val = d from (i s).2) with e | e
  · exact e
  by_cases t : b = d
  · exact e.trans t.symm
  exact (u s b (by simp [s]) t e).elim

theorem bounded_chart (a : E → Nˣ) (e : B →+* N) (U : ValuationSubring N)
    (h : ∀ c, e c ∈ U) :
    ∃ (i : Choice E) (d : E), baseRing e (weight a) i ≤ U.toSubring ∧
      ∀ b, (a b).val * (a d).val⁻¹ ∈ baseRing e (weight a) i := by
  obtain ⟨i,d,t,m⟩ := ordered_choice fun b => U.valuation (a b).val
  refine ⟨i,d,generates a e h ?_,fun b => ?_⟩
  · intro s b hb
    change _ ∈ U
    rw [← U.valuation_le_one_iff,Units.val_div_eq_div_val,map_div₀,
      div_le_iff₀ (U.valuation.pos_iff.mpr (a b).ne_zero),one_mul]
    exact t s b hb
  obtain ⟨s,r,q⟩ := m b
  have l := chart a e i s d q
  rwa [r,Units.val_div_eq_div_val,div_eq_mul_inv] at l

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
