/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:11:31 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicSplitting.Local

/-! # Finite support of local invariants of a continuous global Brauer class

The open-subgroup argument adapts the compactness step of
`IsLocalGalois.classOfInv_bijective` from the GRH ClassField library
(Anthropic, PBC, 2026, Apache-2.0). See `vendor/ClassField/NOTICE`.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicSplitting

open NumberField Filter DiscreteUnits DiscreteModule Subgroup

variable (K : Type) [Field K] [NumberField K] [Algebra K Ω]

private lemma almost_integral (x : Ω) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ A : ClosurePlace, IsPlaceOver A v → A x ≤ 1 := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  let n := Algebra.natDenominator x
  have : NeZero n := ⟨hx.natDenominator_ne_zero⟩
  filter_upwards [(finite_natCast_mem (K := K) n).eventually_cofinite_notMem] with v hv
  intro A h
  have hv' : A n = 1 := h.valuation_natCast_eq_one_iff.mpr hv
  have hi : n • x ∈ A := by
    simpa using algebraMap_ringOfIntegers_mem A
      (⟨n • x, Algebra.isIntegral_natDenominator_smul x⟩ : 𝓞 Ω)
  have hu : A (n • x) ≤ 1 := (A.valuation_le_one_iff _).mpr hi
  simpa only [nsmul_eq_mul, map_mul, hv', one_mul] using hu

lemma almost_unit (x : DiscreteUnits Ω) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ A : ClosurePlace, IsPlaceOver A v → A x.toMul = 1 := by
  filter_upwards [almost_integral K x.toMul, almost_integral K (x.toMul.1)⁻¹] with v h h'
  intro A p
  apply le_antisymm (h A p)
  have hu := h' A p
  rw [map_inv₀] at hu
  exact (inv_le_one₀ (by exact lt_of_le_of_ne bot_le ((map_ne_zero _).mpr x.toMul.ne_zero).symm)).mp hu

variable {K} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- A continuous cocycle is unramified and unit-valued outside finitely many primes. -/
lemma finite_support (α : (unitsModule Γ).H2) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ A : ClosurePlace, IsPlaceOver A v →
      (unitsModule Γ).resH2 (decompGroup Γ A) α = 0 := by
  induction α using Quotient.ind with
  | _ a =>
  change Z2 (@unitsRep Γ Ω _ _ _) at a
  -- Continuity and compactness give uniform neighborhoods of the
  -- identity in both arguments. At almost every place each of these
  -- neighborhoods contains inertia.
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_apply_eq a.2.1
  obtain ⟨W, hw⟩ := exists_openNormalSubgroup_apply_eq (a.2.1.comp continuous_swap)
  -- Only finitely many algebraic numbers occur as cocycle values.
  have hfin : (Set.range a.1).Finite := (isCompact_range a.2.1).finite_of_discrete
  have hval := (eventually_all_finite hfin).mpr (fun x _ => almost_unit K x)
  filter_upwards [hval, finite_ramified (K := K) U.1.2, finite_ramified (K := K) W.1.2]
    with v hv u w
  intro A p
  let D := decompGroup Γ A
  have : IsLocalGalois D (fixedFieldOf D) A := (p.decompGroup_spec Γ).1
  let f : Z2 (@unitsRep D Ω _ _ _) :=
    ⟨fun z => a.1 (z.1, z.2),
      a.2.1.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)),
      fun g h k => a.2.2 g h k⟩
  apply local_unramified (Γ := D) (A := A) f
  · exact fun g h => hv _ ⟨(g,h), rfl⟩ A p
  · intro i hi g
    exact hu i (u A p hi) g
  · intro g i hi
    exact hw i (w A p hi) g

omit [NumberField K] in
/-- Each continuous class vanishes on an open subgroup, hence has finite order. -/
lemma open_split (α : (unitsModule Γ).H2) :
    ∃ U : OpenSubgroup Γ, (unitsModule Γ).resH2 U.1 α = 0 := by
  induction α using Quotient.ind with
  | _ a =>
  obtain ⟨U, hu⟩ := exists_openNormalSubgroup_apply_eq (a.2.1.comp continuous_swap)
  refine ⟨U.1, ?_⟩
  exact (Submodule.ker_mkQ _).ge ⟨_, continuous_const, fun g k =>
      (hu k k.2 g).trans (by simpa using! a.2.2 g 1 1)⟩

end CatLib.CyclotomicSplitting
