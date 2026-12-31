/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:33:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartTraces
public import CatLib.FusionCategory.Frobenius.RootTests

/-! # Coordinates on the line with three marked points

Use one parameter on each of the opens excluding two of the three
sections. Each parameter has transcendental residue at the Gauss point.
-/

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


abbrev pt (x : N) : Unit → N := fun _ => x

theorem ind (h : Transcendental k x) : AlgebraicIndependent k (pt x) :=
  (algebraicIndependent_singleton_iff ()).mpr h

theorem sub_tr (h : Transcendental k x) : Transcendental k (1-x) :=
  fun t => h (by simpa using isAlgebraic_one.sub t)

theorem inv_tr (h : Transcendental k x) : Transcendental k x⁻¹ :=
  fun t => h (by simpa using t.inv)

theorem unit_val (v : Gauss V W (pt x)) : W.valuation x = 1 := by
  let _ := v.above.embed.toAlgebra
  have h := ((v.above.gauss_iff v.vars).mp v).transcendental ()
  exact (W.valuation_eq_one_iff ⟨_,v.vars ()⟩).mp ((residue_ne_zero_iff_isUnit _).mp
    (fun e => h (by rw [atResidue,e]; exact isAlgebraic_zero)))

theorem sub_gauss (v : Gauss V W (pt x)) : Gauss V W (pt (1-x)) := by
  let _ := v.above.embed.toAlgebra
  have w : ∀ i, pt (1-x) i ∈ W := fun i => W.sub_mem W.one_mem (v.vars i)
  apply (v.above.gauss_iff w).mpr
  apply (algebraicIndependent_singleton_iff ()).mpr
  have e : atResidue w () = 1 - atResidue v.vars () := by
    rw [atResidue,atResidue,← map_one (residue W),← map_sub]; rfl
  rw [e]
  exact sub_tr (((v.above.gauss_iff v.vars).mp v).transcendental ())

theorem inv_gauss (v : Gauss V W (pt x)) : Gauss V W (pt x⁻¹) := by
  let _ := v.above.embed.toAlgebra
  have w : ∀ i, pt x⁻¹ i ∈ W := fun _ => (W.valuation_le_one_iff x⁻¹).mp (by
    rw [map_inv₀,unit_val v,inv_one])
  have nx : x ≠ 0 := W.valuation.ne_zero_iff.mp (by rw [unit_val v]; exact one_ne_zero)
  apply (v.above.gauss_iff w).mpr
  apply (algebraicIndependent_singleton_iff ()).mpr
  have e : atResidue w () = (atResidue v.vars ())⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [atResidue,atResidue,← map_mul,← map_one (residue W)]
    exact congrArg (residue W) (Subtype.ext (inv_mul_cancel₀ nx))
  rw [e]
  exact inv_tr (((v.above.gauss_iff v.vars).mp v).transcendental ())

/-- The chosen parameter vanishes at one of the marked points. -/
inductive Coord (x : N) : N → Prop where
  | zero : Coord x x
  | one : Coord x (1-x)
  | infinity : Coord x x⁻¹

theorem Coord.trans (c : Coord x t) (h : Transcendental k x) : Transcendental k t := by
  cases c
  · exact h
  · exact sub_tr h
  · exact inv_tr h

theorem Coord.gauss (c : Coord x t) (h : Gauss V W (pt x)) : Gauss V W (pt t) := by
  cases c
  · exact h
  · exact sub_gauss h
  · exact inv_gauss h

theorem adjoin (k : Type) [Field k] [Algebra k N] (x : N) : x ∈ fixedField k (pt x) :=
  IntermediateField.subset_adjoin k _ (mem_range_self (f := pt x) ())

theorem Coord.field (c : Coord x t) (k : Type) [Field k] [Algebra k N] :
    fixedField k (pt x) = fixedField k (pt t) := by
  have dir {s z : N} (h : s ∈ fixedField k (pt z)) :
      fixedField k (pt s) ≤ fixedField k (pt z) :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨_,rfl⟩; exact h)
  cases c
  · rfl
  · refine le_antisymm (dir ?_) (dir (sub_mem (one_mem _) (adjoin k x)))
    simpa using sub_mem (one_mem _) (adjoin k (1-x))
  · refine le_antisymm (dir ?_) (dir (IntermediateField.inv_mem _ (adjoin k x)))
    simpa using IntermediateField.inv_mem _ (adjoin k x⁻¹)

omit [Algebra k N] in
theorem Coord.open_val (c : Coord x t) (a : U.valuation t = 1)
    (b : U.valuation (1-t) = 1) :
    U.valuation x = 1 ∧ U.valuation (1-x) = 1 := by
  cases c
  · exact ⟨a,b⟩
  · exact ⟨by simpa using b,a⟩
  rw [map_inv₀,inv_eq_one] at a
  have n := U.valuation.ne_zero_iff.mp (show U.valuation x ≠ 0 by rw [a]; exact one_ne_zero)
  have q := congrArg (fun u => u * U.valuation x) b
  rw [← map_mul,sub_mul,inv_mul_cancel₀ n,one_mul,one_mul,a,Valuation.map_sub_swap] at q
  exact ⟨a,q⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
