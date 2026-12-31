/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:37:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameValues

/-! # Powers of inertia and leading coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open IsLocalRing

variable {F E : Type} [Field F] [Field E] [Algebra F E] {V : ValuationSubring E}
    {p m : ℕ} {x t : E}

def stabilizing (F : Type) [Field F] [Algebra F E] (V : ValuationSubring E) :
    Subgroup Gal(E/F) where
  carrier := {g | (∀ z, g z ∈ V ↔ z ∈ V) ∧ (∀ z ∈ V, V.valuation (g z - z) < 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨a,b⟩ ⟨c,d⟩
    refine ⟨fun z => (a _).trans (c z),fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply,← sub_add_sub_cancel _ (h z) z]
    exact (V.valuation.map_add _ _).trans_lt (max_lt (b _ ((c z).mpr hz)) (d z hz))
  inv_mem' := by
    rintro g ⟨a,b⟩
    have eq (z) : g (g⁻¹ z) = z := g.apply_symm_apply z
    have m (z) : g⁻¹ z ∈ V ↔ z ∈ V := by rw [← a (g⁻¹ z),eq]
    refine ⟨m,fun z hz => ?_⟩
    have t := b _ ((m z).mpr hz)
    rwa [eq,V.valuation.map_sub_swap] at t

theorem move_le (g : stabilizing F V) {x y : E}
    (h : V.valuation (g.val x) ≤ V.valuation (g.val y)) :
    V.valuation x ≤ V.valuation y := by
  obtain ⟨a,e⟩ := (V.valuation_le_iff _ _).mp h
  have m : g.val.symm a.val ∈ V := (g.property.1 _).mp (by rw [g.val.apply_symm_apply]; exact a.2)
  exact (V.valuation_le_iff _ _).mpr ⟨⟨_,m⟩,g.val.injective
    (by rw [map_mul,g.val.apply_symm_apply,e])⟩

theorem move_eq (g : stabilizing F V) (pos : 0 < m) (fix : (g.val^m) x = x) :
    V.valuation (g.val x) ≤ V.valuation x := by
  by_contra! e
  have u (i : ℕ) : V.valuation ((g.val^i) x) < V.valuation ((g.val^(i+1)) x) := by
    induction i with
    | zero => simpa using e
    | succ i ih =>
      rw [pow_succ' _ i,pow_succ' _ (i+1),AlgEquiv.mul_apply,AlgEquiv.mul_apply]
      exact lt_of_not_ge (fun h => ih.not_ge (move_le g h))
  have v := (strictMono_nat_of_lt_succ u) pos
  simp [fix] at v

theorem leading_power (g : stabilizing F V) (pos : 0 < m) (fix : (g.val^m) x = x)
    (nz : x ≠ 0) : ∃ a : V, residue V a = 1 ∧ a.val * x^m = g.val (x^m) := by
  obtain ⟨a,e⟩ := (V.valuation_le_iff _ _).mp (move_eq g pos fix)
  have aux (i : ℕ) : ∃ b : V, b.val * x = (g.val^i) x ∧ residue V b = residue V a ^ i := by
    induction i with
    | zero => exact ⟨1,by simp⟩
    | succ i ih =>
      obtain ⟨b,hb,r⟩ := ih
      let c : V := ⟨_,(g.property.1 _).mpr b.2⟩
      have same : residue V c = residue V b := by
        rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,V.valuation_lt_one_iff]
        exact g.property.2 _ b.2
      refine ⟨c*a,?_,by rw [map_mul,same,r,pow_succ]⟩
      change g.val b.val * a.val * x = _
      rw [mul_assoc,e,← map_mul,hb,pow_succ',AlgEquiv.mul_apply]
  obtain ⟨b,eq,r⟩ := aux m
  have h : b = 1 := Subtype.ext (mul_right_cancel₀ nz (eq.trans (fix.trans (one_mul x).symm)))
  refine ⟨a^m,by rw [map_pow,← r,h,map_one],?_⟩
  change a.val ^ m * x ^ m = _
  rw [← mul_pow,e,map_pow]

end Axis

end CatLib.Frobenius.External.Companion.Specialization
