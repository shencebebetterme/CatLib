/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:37:48 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankNormBound
public import CatLib.FusionCategory.Center.CharacterProjector

/-! # Uniform denominators and finite fusion rules

For any family of rank-`n` complex modular categories, the following are equivalent.

* The labeled fusion tables form a finite set.
* The inverse spherical dimensions form a finite set.
* Some `m` clears every denominator using `rankConductor n ^ m`.

The forward implication uses character independence on the based rings.
Categorical Cauchy places each inverse dimension in the fixed localization,
and the field-norm bound gives the converse. The theorem
`ModularRankModel.uniform_exponent` in `RankFiniteness` gives the common
exponent for all complex modular categories of rank `n`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The character set `A →+* ℂ` of a ring with a finite integral basis is finite. -/
theorem finite_complex_characters {I A : Type*} [Fintype I] [Ring A] (B : Module.Basis I ℤ A) :
    Finite (A →+* ℂ) :=
  (characterRows_linearIndependent B (id : (A →+* ℂ) → A →+* ℂ) Function.injective_id).finite

variable {n : ℕ}

/-- The complex character rows of a fusion table, allowing all unit and dual labels. -/
def FusionTable.characterRows (t : FusionTable n) : Set (Fin n → ℂ) :=
  ⋃ u : Fin n, ⋃ d : Fin n → Fin n, ⋃ h : t.Laws u d,
    Set.range fun χ : h.regularAlgebra →+* ℂ => fun i => χ (h.basis i)

theorem FusionTable.characterRows_finite (t : FusionTable n) : t.characterRows.Finite := by
  refine Set.finite_iUnion fun u => Set.finite_iUnion fun d => Set.finite_iUnion fun h => ?_
  let := finite_complex_characters h.basis
  exact Set.finite_range _

section Single
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The values of any Grothendieck ring character lie in the finite list
of character rows of the labeled multiplication table. -/
theorem character_mem_categoryTable_rows (e : Fin n ≃ SimpleClass C)
    (χ : GrothendieckRing C →+* ℂ) :
    (fun i => χ (GrothendieckRing.of (e i).rep)) ∈ (categoryTable ℂ e).characterRows := by
  refine Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr ⟨categoryTable_laws ℂ e,
    χ.comp (categoryTableRingEquiv ℂ e).toRingHom,?_⟩⟩⟩
  funext i
  simp

variable [BraidedCategory C] (r : RibbonStructure C)

/-- The reciprocal global dimension `1 / ∑ᵢ |dᵢ|²` of a ribbon category. -/
def inverseRibbonDimension : ℂ :=
  ((∑ j : SimpleClass C, ‖ribbonSimpleDimension r j‖ ^ 2 : ℝ) : ℂ)⁻¹

/-- The dimension row `dᵢ` belongs to the finite list of characters of the table. -/
theorem ribbonDimension_mem_categoryTable_rows (e : Fin n ≃ SimpleClass C) :
    (fun i => ribbonSimpleDimension r (e i)) ∈ (categoryTable ℂ e).characterRows := by
  simpa only [pivotalCharacter_of] using
    character_mem_categoryTable_rows e (pivotalCharacter r.toBraidingTwist.toPivotal)

end Single

/-- For a finite set of elements integral away from `N`, one power `N^m`
clears all denominators simultaneously. -/
theorem uniform_power_of_finite_integralAway {N : ℕ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ x ∈ s, x ∈ integralAway N) :
    ∃ m : ℕ, ∀ x ∈ s, IsIntegral ℤ ((N : ℂ)^m * x) := by
  let := hs.fintype
  have den (x : s) : ∃ m : ℕ, IsIntegral ℤ ((N : ℂ)^m * (x : ℂ)) := h x.val x.property
  choose q hq using den
  let m := ∑ x : s, q x
  refine ⟨m,fun x hx => ?_⟩
  let y : s := ⟨x,hx⟩
  have le : q y ≤ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [← Nat.sub_add_cancel le,pow_add,mul_assoc]
  exact ((isIntegral_natCast (R := ℤ) (B := ℂ) N).pow _).mul (hq y)

section Family
universe u v w
variable {I : Type w} {C : I → Type u} [∀ s, Category.{v} (C s)]
    [∀ s, FusionCategory ℂ (C s)] [∀ s, Fintype (SimpleClass (C s))]
    [∀ s, BraidedCategory (C s)] (r : ∀ s, RibbonStructure (C s))
    (hm : ∀ s, (r s).IsModular ℂ) (e : ∀ s, Fin n ≃ SimpleClass (C s))

/-- In any family with finitely many multiplication tables, only finitely
many ribbon dimension rows `i ↦ dᵢ` occur. Modularity is unnecessary here. -/
theorem finite_ribbon_rows_of_finite_tables
    (h : (Set.range fun s => categoryTable ℂ (e s)).Finite) :
    (Set.range fun s i => ribbonSimpleDimension (r s) (e s i)).Finite := by
  apply (h.biUnion fun t _ => FusionTable.characterRows_finite t).subset
  rintro _ ⟨s,rfl⟩
  exact Set.mem_biUnion ⟨s,rfl⟩ (ribbonDimension_mem_categoryTable_rows (r s) (e s))

/-- Finitely many tables give only finitely many values of `1 / dim(C)`. -/
theorem finite_inverseRibbonDimension_of_finite_tables
    (h : (Set.range fun s => categoryTable ℂ (e s)).Finite) :
    (Set.range fun s => inverseRibbonDimension (r s)).Finite := by
  apply ((finite_ribbon_rows_of_finite_tables r e h).image
    (fun v => ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)⁻¹)).subset
  rintro _ ⟨s,rfl⟩
  refine ⟨_,⟨s,rfl⟩,?_⟩
  simp only [inverseRibbonDimension]
  rw [Equiv.sum_comp (e s) (fun i => ‖ribbonSimpleDimension (r s) i‖ ^ 2)]

include hm e in
/-- Finitely many values of `1 / dim(C)` allow one common rank-conductor power
to clear the denominators across an arbitrary modular family. -/
theorem uniform_exponent_of_finite_inverseRibbonDimension
    (hd : (Set.range fun s => inverseRibbonDimension (r s)).Finite) :
    ∃ m : ℕ, ∀ s, IsIntegral ℤ ((rankConductor n : ℂ)^m * inverseRibbonDimension (r s)) := by
  have ha : ∀ x ∈ Set.range (fun s => inverseRibbonDimension (r s)),
      x ∈ integralAway (rankConductor n) := by
    rintro _ ⟨s,rfl⟩
    exact (modular_rank_arithmetic (r s) (hm s) (e s)).2
  obtain ⟨m,h⟩ := uniform_power_of_finite_integralAway hd ha
  exact ⟨m,fun s => h _ ⟨s,rfl⟩⟩

include hm e in
/-- Finite fusion rules in a fixed-rank modular family are equivalent to
a uniform exponent clearing the inverse dimensions. -/
theorem finite_modular_tables_iff_uniform_exponent :
    (Set.range fun s => categoryTable ℂ (e s)).Finite ↔
      ∃ m : ℕ, ∀ s, IsIntegral ℤ ((rankConductor n : ℂ)^m * inverseRibbonDimension (r s)) := by
  constructor
  · intro ht
    exact uniform_exponent_of_finite_inverseRibbonDimension r hm e
      (finite_inverseRibbonDimension_of_finite_tables r e ht)
  · rintro ⟨m,h⟩
    apply (boundedFusionTables_finite n ((rankConductor n ^ m) ^ (rankConductor n).totient)).subset
    rintro _ ⟨s,rfl⟩
    apply modular_table_mem_of_denominator (r s) (hm s) (e s) (pow_pos (rankConductor_pos n) m)
    rw [Nat.cast_pow,div_eq_mul_inv]
    exact h s

include hm e in
/-- For fixed modular rank, finite fusion tables are equivalent to a finite set
of spherical global dimensions, expressed via their reciprocals. -/
theorem finite_modular_tables_iff_finite_inverseRibbonDimension :
    (Set.range fun s => categoryTable ℂ (e s)).Finite ↔
      (Set.range fun s => inverseRibbonDimension (r s)).Finite :=
  ⟨finite_inverseRibbonDimension_of_finite_tables r e,fun h =>
    (finite_modular_tables_iff_uniform_exponent r hm e).mpr
      (uniform_exponent_of_finite_inverseRibbonDimension r hm e h)⟩

end Family
end CatLib
