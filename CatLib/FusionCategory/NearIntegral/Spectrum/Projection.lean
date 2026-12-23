/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 06:55:48 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Moment

/-! # Integral polynomials on a modular character column -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory GrothendieckRing Finset
open scoped Classical
open ModularDimension
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ)
local notation "I" => SimpleClass C
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : I, (d i)^2
local notation "χ" => hopfLinkCharacter r
include hm

theorem integral_moment (X : GrothendieckRing C) :
    ∃ f : ℤ, D * (f : ℂ) = ∑ i : I, (d i)^2 * χ i X := by
  let b := simpleBasis (C:=C) ℂ
  let t := b.repr X
  let v := fusionUnitClass (C:=C) ℂ
  have col (j : I) : ∑ i : I, (d i)^2 * χ i (b j) =
      if j = v then D else 0 := by
    have o := sMatrix_orthogonality r hm j v
    unfold v at *
    simp only [sMatrix_move_dual_over ℂ r hm, sMatrix_vacuum,
      ribbonTrace_id_eq_ribbonSimpleDimension,ribbonSimpleDimension_dual_over ℂ r] at o
    rw [← o]
    apply sum_congr rfl
    intro i _
    unfold b
    rw [simpleBasis_apply,hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
      sMatrix_swap r i j]
    have nz := ribbonSimpleDimension_ne_zero r i
    field_simp
  refine ⟨t v,?_⟩
  have w : ∑ j : I, t j • b j = X := b.sum_repr X
  calc
    _ = ∑ j : I, (t j : ℂ) * (∑ i : I, (d i)^2 * χ i (b j)) := by
      simp [col,mul_ite,mul_comm]
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      conv_rhs => rw [← w]
      simp only [map_sum,zsmul_eq_mul,mul_sum,map_mul,map_intCast]
      apply sum_congr rfl
      intro j _
      ring

/-- An integral polynomial vanishing at the intermediate reciprocal pairs.
The extra linear factor at each step cancels a power of the argument at the
two outer roots. -/
def traceFilter (M : ℤ) (T : Finset ℤ) (y : ℂ) :=
  ∏ k ∈ T, (y^2-((k : ℂ)+2)*y+1)*((M : ℂ)+2-y)

omit hm in
theorem traceFilter_realization (T : Finset ℤ) (M : ℤ) (Z : GrothendieckRing C) :
    ∃ V : GrothendieckRing C, ∀ i, χ i V = traceFilter M T (χ i Z) := by
  let q (k : ℤ) := (Z^2-((k : GrothendieckRing C)+2)*Z+1)*((M : GrothendieckRing C)+2-Z)
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by simp [traceFilter]⟩
  | @insert k T hk ih =>
    obtain ⟨V,v⟩ := ih
    refine ⟨q k * V,fun i => ?_⟩
    rw [map_mul,v]
    simp only [traceFilter,prod_insert hk,q,map_mul,map_sub,map_pow,map_add,map_intCast,
      map_ofNat,map_one]

theorem filtered_moment (z : I) (M : ℤ) (T : Finset ℤ) :
    ∃ f : ℤ, D * (f : ℂ) = ∑ i : I, (d i)^2 *
      (((r.sMatrix ℂ z i/d i)^3 - r.sMatrix ℂ z i/d i) *
      traceFilter M T (r.sMatrix ℂ z i/d i)) := by
  let Z := of z.rep
  have e (i : I) : χ i Z = r.sMatrix ℂ z i / d i := by
    rw [hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,sMatrix_swap r i z]
  obtain ⟨V,v⟩ := traceFilter_realization r T M Z
  obtain ⟨f,t⟩ := integral_moment r hm ((Z^3-Z) * V)
  exact ⟨f,by simpa only [map_mul,map_sub,map_pow,v,e] using t⟩

/-- Pair the filtered square with any simple class. -/
theorem filtered_link (z j : I) (M : ℤ) (T : Finset ℤ) :
    ∃ f : ℤ, D * (f : ℂ) =
      ∑ i : I, (r.sMatrix ℂ z i * r.sMatrix ℂ z i * r.sMatrix ℂ j i / d i -
        d i * r.sMatrix ℂ j i) * traceFilter M T (r.sMatrix ℂ z i / d i) := by
  obtain ⟨V,v⟩ := traceFilter_realization r T M (of z.rep)
  obtain ⟨f,t⟩ := integral_moment r hm (((of z.rep)^2-1) * V * of j.rep)
  refine ⟨f,t.trans (sum_congr rfl fun i _ => ?_)⟩
  rw [map_mul,map_mul,map_sub,map_pow,map_one,v,hopfLinkCharacter_simple,
    hopfLinkCharacter_simple,ribbonTrace_id_eq_ribbonSimpleDimension,
    sMatrix_swap r i z,sMatrix_swap r i j]
  have nz := ribbonSimpleDimension_ne_zero r i
  field_simp

end CatLib.FusionCenter
