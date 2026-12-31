/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:39:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceFrames

/-! # Detecting distinct extensions of a valuation by an indicator -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open IsLocalRing
variable {N G : Type} [Field N] [Group G] {ρ : G →* RingAut N}
    {W : ValuationSubring N} {D S : Subring N} {x r : N}

def Binary (u : G → N) : Prop := ∀ g, u g = 0 ∨ u g = 1

def Near (ρ : G →* RingAut N) (W : ValuationSubring N) (u : G → N) (x c : N) : Prop :=
  ∀ g, W.valuation (ρ g x - u g) < W.valuation c

variable {u : G → N} {s : N}

theorem Near.indicator (h : Near ρ W u x 1) (v : Binary u) : Indicator ρ W x := by
  intro g
  have a := h g
  rw [map_one] at a
  rcases v g with e|e
  · rw [e,sub_zero] at a; exact Or.inl a
  exact Or.inr (e ▸ a)

theorem Near.move (h : Near ρ W u x s) (e : ∀ g, W.valuation (ρ g (x-r)) < W.valuation s) :
    Near ρ W u r s := by
  intro g
  have a := W.valuation.map_sub (ρ g x - u g) (ρ g (x-r))
  rw [map_sub (ρ g),sub_sub_sub_cancel_left] at a
  exact a.trans_lt (max_lt (h g) (by rw [← map_sub (ρ g)]; exact e g))

theorem inverse_near (s : W.valuation x < 1) : W.valuation ((1+x)⁻¹ - 1) < 1 := by
  have e := W.valuation.map_one_add_of_lt s
  have n := W.valuation.ne_zero_iff.mp (e.trans_ne one_ne_zero)
  rw [show (1+x)⁻¹ - 1 = -(x*(1+x)⁻¹) by
    have u := mul_inv_cancel₀ n
    linear_combination u,
    Valuation.map_neg,map_mul,map_inv₀,e,inv_one,mul_one]
  exact s

theorem separate [Finite G] (scale : Scales ρ W) (a : x ∈ W)
    (g : G) (d : ρ g x ∉ W) :
    ∃ (u : G → N) (y : N), Binary u ∧ u 1 = 1 ∧ u g = 0 ∧ Near ρ W u y 1 := by
  let _ := Fintype.ofFinite G
  let T := Finset.univ.filter (fun h => 1 < W.valuation (ρ h x))
  have big (h) : h ∈ T ↔ 1 < W.valuation (ρ h x) := by simp [T]
  have hg := (big g).mpr (lt_of_not_ge (mt (W.valuation_le_one_iff _).mp d))
  obtain ⟨h,m,l⟩ := T.exists_min_image (fun k => W.valuation (ρ k x)) ⟨_,hg⟩
  obtain ⟨c,f,e⟩ := scale (ρ h x)
  have w : 1 < W.valuation c := e ▸ (big h).mp m
  have p := zero_lt_one.trans w
  have o : (1:G) ∉ T := fun t => (show 1 < W.valuation x by
    simpa using (big _).mp t).not_ge ((W.valuation_le_one_iff _).mpr a)
  refine ⟨fun k => if k ∈ T then 0 else 1,(1 + x^2/c)⁻¹,
    fun k => by dsimp only; split <;> simp,ite_eq_right o,ite_eq_left hg,fun k => ?_⟩
  rw [map_inv₀,map_add,map_one,map_div₀,map_pow,f k,map_one]
  dsimp only
  split
  next t =>
    have b : 1 < W.valuation ((ρ k x)^2 / c) := by
      rw [map_div₀,map_pow,lt_div_iff₀ p,one_mul,sq]
      exact (e ▸ l k t : W.valuation c ≤ W.valuation (ρ k x)).trans_lt
        (lt_mul_of_one_lt_right (zero_lt_one.trans ((big k).mp t)) ((big k).mp t))
    rw [sub_zero,map_inv₀,W.valuation.map_add_eq_of_lt_right (by rw [map_one]; exact b)]
    exact inv_lt_one_of_one_lt₀ b
  next t =>
    apply inverse_near
    rw [map_div₀,map_pow,div_lt_iff₀ p,one_mul]
    exact (pow_le_one₀ zero_le (le_of_not_gt (mt (big k).mpr t))).trans_lt w

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
