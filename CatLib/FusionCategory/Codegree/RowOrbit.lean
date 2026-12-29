/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:39:04 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterRank
public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.NumberTheory.FixedIntegers

/-! # Support of an integral-codegree character

The Galois conjugates of a character have common support. On each
supported column the product of their values is a nonzero integer,
so the average squared absolute value is at least one. This gives
a bound and a sharp equality test without a commutativity hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
open Finset

/-- Row independence gives finiteness even before constructing a full family. -/
theorem finite_rows : Finite (GrothendieckRing C →+* ℂ) := by
  apply Finite.of_not_infinite
  intro inf
  let f := Infinite.natEmbedding R
  have h := row_bound (fun i : Fin (Fintype.card I + 1) => f i.val)
    (fun _ _ e => Fin.ext (f.injective e))
  rw [Fintype.card_fin] at h
  omega

/-- The nonvanishing simple columns of a character. -/
def rowSupport (χ : R) : Finset I :=
  univ.filter fun i => χ (GrothendieckRing.of i.rep) ≠ 0

@[simp] theorem mem_rowSupport (χ : R) (i : I) :
    i ∈ rowSupport χ ↔ χ (GrothendieckRing.of i.rep) ≠ 0 := by simp [rowSupport]

omit [Fintype (SimpleClass C)] in
theorem row_unit (χ : R) : χ (GrothendieckRing.of (o).rep) = 1 := by
  rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]

@[simp] theorem unit_mem_rowSupport (χ : R) : o ∈ rowSupport χ := by simp [row_unit]

/-- The row orbit under rational automorphisms of the character field. -/
def rowOrbit (χ : R) : Finset R :=
  let := finite_rows (C := C)
  (Set.range (fun σ : G => σ.toRingHom.comp χ)).toFinite.toFinset

theorem mem_rowOrbit (χ ψ : R) : ψ ∈ rowOrbit χ ↔ ∃ σ : G, σ.toRingHom.comp χ = ψ :=
  Set.Finite.mem_toFinset _

@[simp] theorem self_mem_rowOrbit (χ : R) : χ ∈ rowOrbit χ :=
  (mem_rowOrbit χ χ).mpr ⟨AlgEquiv.refl,rfl⟩

theorem comp_mem_rowOrbit (χ : R) (σ : G) : σ.toRingHom.comp χ ∈ rowOrbit χ :=
  (mem_rowOrbit _ _).mpr ⟨σ,rfl⟩

theorem rowOrbit_closed (χ : R) (σ : G) (ψ : R) (h : ψ ∈ rowOrbit χ) :
    σ.toRingHom.comp ψ ∈ rowOrbit χ := by
  obtain ⟨τ,rfl⟩ := (mem_rowOrbit χ ψ).mp h
  exact comp_mem_rowOrbit χ (τ.trans σ)

theorem rowSupport_eq {χ ψ : R} (h : ψ ∈ rowOrbit χ) : rowSupport ψ = rowSupport χ := by
  obtain ⟨τ,rfl⟩ := (mem_rowOrbit χ ψ).mp h
  ext i
  simp

theorem codegree_eq_of_mem_orbit {χ ψ : R} (h : ψ ∈ rowOrbit χ)
    {n : ℕ} (hn : dualCodegree χ = n) : dualCodegree ψ = n := by
  obtain ⟨τ,rfl⟩ := (mem_rowOrbit χ ψ).mp h
  rw [dualCodegree_comp,hn,map_natCast]

theorem sum_rowSupport (χ : R) :
    ∑ i ∈ rowSupport χ, Complex.normSq (χ (GrothendieckRing.of i.rep)) =
      (dualCodegree χ).re := by
  rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
  apply sum_subset (subset_univ _)
  intro i _ h
  simp only [mem_rowSupport,not_not] at h
  rw [h,Complex.normSq_zero]

/-- The product in a supported column is a nonzero rational integer. -/
theorem orbit_product {χ : R} {i : I} (hi : i ∈ rowSupport χ) :
    ∃ a : ℤ, a ≠ 0 ∧ (a : ℂ) = ∏ ψ ∈ rowOrbit χ, ψ (GrothendieckRing.of i.rep) := by
  let x := GrothendieckRing.of i.rep
  have int : IsIntegral ℤ (∏ ψ ∈ rowOrbit χ, ψ x) :=
    IsIntegral.prod _ (fun ψ _ => grothendieck_character_isIntegral ψ x)
  have fix (σ : G) : σ (∏ ψ ∈ rowOrbit χ, ψ x) = ∏ ψ ∈ rowOrbit χ, ψ x := by
    rw [map_prod]
    refine prod_nbij' (fun ψ => σ.toRingHom.comp ψ) (fun ψ => σ.symm.toRingHom.comp ψ)
      (rowOrbit_closed χ σ) (rowOrbit_closed χ σ.symm) ?_ ?_ (fun _ _ => rfl)
    · intro ψ _
      ext y
      exact σ.symm_apply_apply _
    · intro ψ _
      ext y
      exact σ.apply_symm_apply _
  obtain ⟨a,e⟩ := integer_of_fixed_complex int fix
  refine ⟨a,?_,e⟩
  intro h
  have ne : ∏ ψ ∈ rowOrbit χ, ψ x ≠ 0 := prod_ne_zero_iff.mpr fun ψ hψ =>
    (mem_rowSupport _ _).mp ((rowSupport_eq hψ).symm ▸ hi)
  exact ne (e.symm.trans (by simp [h]))

end CatLib.Codegree
