/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:08:47 +08:00
-/
module

public import CatLib.Modular.FormalCodegree
public import CatLib.NumberTheory.UnitFractions
public import CatLib.NumberTheory.CodegreeNorm
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Finiteness.Functors

/-! # Fixed-rank fusion rules in the weakly integral modular case

For `mᵢ = FPdim(Xᵢ)²` and `D = ∑ᵢ mᵢ`, modularity gives `mᵢ ∣ D`.
The integers `D/mᵢ` solve a unit-fraction equation and one of them is `D`.
This bounds the full multiplication table including all multiplicities.

Compare Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §3. This argument for the weakly integral case uses Dickson's lemma.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {n : ℕ}

section General
variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]

/-- Every fusion coefficient is bounded above by the global FP dimension. -/
theorem fusionMultiplicity_le_globalFPDim (i j l : SimpleClass C) :
    (fusionMultiplicity k i.rep j.rep l.rep : ℝ) ≤ fusionGlobalFPDim (C := C) k := by
  have b (a : SimpleClass C) : fusionFPDim k a.rep ^ 2 ≤ fusionGlobalFPDim (C := C) k := by
    rw [fusionGlobalFPDim_numbering k (Equiv.refl (SimpleClass C))]
    exact Finset.single_le_sum (f := fun a : SimpleClass C => fusionFPDim k a.rep ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  apply (multiplicity_le_fpDim k (i.rep ⊗ j.rep) l).trans
  rw [fusionFPDim_tensor]
  nlinarith [b i,b j,sq_nonneg (fusionFPDim k i.rep - fusionFPDim k j.rep)]

/-- A finite set containing every rank-`n` fusion table of dimension at most `B`. -/
def boundedFusionTables (n B : ℕ) : Set (FusionTable n) :=
  Set.range fun T : Fin n → Fin n → Fin n → Fin (B+1) => fun i j l => (T i j l).val

theorem boundedFusionTables_finite (n B : ℕ) : (boundedFusionTables n B).Finite :=
  Set.finite_range _

theorem categoryTable_mem_bounded (e : Fin n ≃ SimpleClass C) {B : ℕ}
    (h : fusionGlobalFPDim (C := C) k ≤ B) : categoryTable k e ∈ boundedFusionTables n B := by
  have b (i j l : Fin n) : categoryTable k e i j l ≤ B := by
    unfold categoryTable
    exact_mod_cast (fusionMultiplicity_le_globalFPDim k (e i) (e j) (e l)).trans h
  exact ⟨fun i j l => ⟨_, Nat.lt_succ_of_le (b i j l)⟩,rfl⟩

end General

/-- A bound shared by all weakly integral modular categories of rank `n`. -/
def modularDimensionBound (n : ℕ) : ℕ := (exists_bound_of_dvd_sum (Fin n)).choose

variable [FusionCategory ℂ C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular ℂ) (hw : IsWeaklyIntegralFusion (C := C) ℂ)

include hm hw

/-- Each integer `FPdim(Xᵢ)²` divides the integer `FPdim(C)`. -/
theorem modular_square_dvd_global {D m : ℕ} (i : SimpleClass C)
    (hD : fusionGlobalFPDim (C := C) ℂ = D) (sq : fusionFPDim ℂ i.rep ^ 2 = m) :
    m ∣ D := by
  have h := modular_codegree_isIntegral r hm i
  simp_rw [simpleDimension_pivotal,
    norm_pivotalDimension_eq_of_weaklyIntegral _ r.isSpherical hw] at h
  rw [fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass C))] at hD
  simp only [Equiv.refl_apply] at hD
  rw [hD,sq,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at h
  have nz : m ≠ 0 := by
    have : 0 < (m : ℝ) := sq ▸ pow_pos (fusionFPDim_rep_pos ℂ i) 2
    exact_mod_cast this.ne'
  have dv := dvd_of_integral_div (a := (D : ℤ)) (b := (m : ℤ))
    (by exact_mod_cast nz) (by simpa using h)
  exact_mod_cast dv

/-- Weak integrality and modularity bound the global dimension at fixed rank. -/
theorem weaklyIntegral_modular_dimension_bound (e : Fin n ≃ SimpleClass C) :
    fusionGlobalFPDim (C := C) ℂ ≤ modularDimensionBound n := by
  choose m pos root using fun i : Fin n => hw.simple_fpDim_sqrt ℂ (e i).rep
  have sq (i) : fusionFPDim ℂ (e i).rep ^ 2 = m i := by
    rw [root, Real.sq_sqrt (by positivity)]
  have hD : fusionGlobalFPDim (C := C) ℂ = ((∑ i, m i : ℕ) : ℝ) := by
    rw [fusionGlobalFPDim_numbering ℂ e,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => sq i
  have unit : ∃ i, m i = 1 := by
    obtain ⟨i,hi⟩ := e.surjective (fusionUnitClass ℂ)
    have h := sq i
    rw [hi,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,one_pow] at h
    exact ⟨i,by exact_mod_cast h.symm⟩
  rw [hD]
  exact_mod_cast (exists_bound_of_dvd_sum (Fin n)).choose_spec m pos unit
    (fun i => modular_square_dvd_global r hm hw (e i) hD (sq i))

/-- Every labeling of the simples gives a table in this one finite set. -/
theorem weaklyIntegral_modular_table_mem (e : Fin n ≃ SimpleClass C) :
    categoryTable ℂ e ∈ boundedFusionTables n (modularDimensionBound n) :=
  categoryTable_mem_bounded ℂ e (weaklyIntegral_modular_dimension_bound r hm hw e)

end CatLib
