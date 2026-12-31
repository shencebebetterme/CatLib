/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:21:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameHorizontalRoots

/-! # Factoring horizontal specialization through the generic residue field -/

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


variable {J : Type} {z : J → N} {D : Subring N} {b : MvPolynomial J V}

theorem divide [Finite G] (d : Tests V z ρ D b W) (st : Stable ρ W.toSubring)
    {a : k} (m : x ∈ integralRing D) (n : x / algebraMap k N a ∈ W) :
    x / algebraMap k N a ∈ integralRing D := by
  rw [d.normalize] at m ⊢
  obtain ⟨_,t⟩ := hull_iff.mp m
  refine hull_iff.mpr ⟨bounded_iff.mpr fun g => st g _ n,fun U i => ?_⟩
  obtain ⟨q,v⟩ := i.2.2
  apply bounded_iff.mpr
  intro g
  rw [map_div₀,d.over.constants a g,div_eq_mul_inv,← map_inv₀]
  exact U.toSubring.mul_mem (bounded_iff.mp (t U i) g) (by
    rw [← aeval_C z a⁻¹]; exact v.mem _)

theorem multiple [Finite G] [IsAlgClosed k] (d : Tests V z ρ D b W)
    (st : Stable ρ W.toSubring) (m : x ∈ integralRing D) (v : W.valuation x < 1) :
    ∃ a : V, residue V a = 0 ∧ ∃ u ∈ integralRing D, x = scalar V N a * u := by
  by_cases n : x = 0
  · exact ⟨0,map_zero _,0,zero_mem _,by rw [mul_zero,n]⟩
  have := d.over.algebraic
  obtain ⟨a,e⟩ := d.gauss.scale x
  let c : V := ⟨a,(d.gauss.regular a).mp ((W.valuation_le_one_iff _).mp (e ▸ v.le))⟩
  have nz : W.valuation (algebraMap k N a) ≠ 0 := e ▸ (W.valuation.ne_zero_iff.mpr n)
  refine ⟨c,(d.gauss.small_const c).mp (show W.valuation (algebraMap k N a) < 1 by rwa [← e]),
    x / algebraMap k N a,divide d st m ?_,(mul_div_cancel₀ _ (W.valuation.ne_zero_iff.mp nz)).symm⟩
  rw [← W.valuation_le_one_iff,map_div₀,e,div_self nz]

theorem lift_reduction [Finite G] [IsAlgClosed k] (d : Tests V z ρ D b W)
    (st : Stable ρ W.toSubring) (f : integralRing D →+* ResidueField V)
    (c : ∀ (a : V) (x : integralRing D), x.val = scalar V N a → f x = residue V a) :
    RingHom.ker (reduce (int_le d.below)) ≤ RingHom.ker f := by
  rintro ⟨x,hx⟩ h
  rw [RingHom.mem_ker,reduce_eq,residue_eq_zero_iff,W.valuation_lt_one_iff] at h
  obtain ⟨a,v,y,m,rfl⟩ := multiple d st hx h
  let u : integralRing D := ⟨_,base_int (d.chart.le (poly_scalar _ _ a))⟩
  change f (u * ⟨y,m⟩) = 0
  rw [map_mul,c a u rfl,v,zero_mul]

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
