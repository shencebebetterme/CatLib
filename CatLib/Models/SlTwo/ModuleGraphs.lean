/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:47:17 +08:00
-/
module

public import CatLib.Models.SlTwo.BracketParameter
public import CatLib.Models.SlTwo.SU2
public import CatLib.FusionCategory.Frobenius.ModuleDynkin

/-! # ADE graphs of indecomposable SU(2) module categories

The vacuum entry of the recoupling matrix gives the negative self-duality
loop at weight one. The action of this line therefore yields an ADE
diagram with Coxeter number equal to the level plus two.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory FusionChannels
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace RecouplingData
variable {k : ℕ} (D : RecouplingData k)

/-- The line of weight one, i.e. spin one half. -/
abbrev spinHalf (hk : 1 ≤ k) : D.Category := D.line ⟨1,by omega⟩

variable (hk : 1 ≤ k)
theorem spinHalf_generator : IsTensorGenerator (D.spinHalf hk) := by
  apply top_unique
  intro X _ P hp _ hx
  have all (a : Weight k) : P (D.line a) := by
    obtain ⟨a,ha⟩ := a
    induction a with
    | zero => exact hp.unit
    | succ a ih =>
      let b : Weight k := ⟨a,by omega⟩
      let c : Weight k := ⟨a+1,ha⟩
      have eq : Module.finrank ℂ (D.line c ⟶ D.spinHalf hk ⊗ D.line b) = 1 := by
        rw [spinHalf,D.line_multiplicity]
        change table k _ b c = 1
        rw [fundamental_rule hk]
        simp [b,c]; omega
      obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (eq.symm ▸ Nat.one_pos)
      let := mono_of_nonzero_from_simple nf
      exact hp.of_mono f (hp.tensor (hx _ rfl) (ih b.isLt))
  apply (hp.iff_support ℂ X).mpr
  intro i _
  obtain ⟨a,rfl⟩ := D.labels.surjective i
  exact hp.of_iso (SimpleClass.repOfIso (D.line a)).symm (all a)

theorem spinHalf_dim :
    fusionFPDim ℂ (D.spinHalf hk) = 2 * Real.cos (Real.pi / (k+2 : ℕ)) := by
  rw [spinHalf,D.line_fpDim,qdim_eq_div_sin]
  have nz : Real.sin (Real.pi / (k+2 : ℝ)) ≠ 0 := by
    have h := qdim_pos k 0
    rw [qdim_eq_div_sin] at h
    intro z
    simp [z] at h
  push_cast
  rw [show Real.pi * (1+1) / (k+2 : ℝ) = 2 * (Real.pi / (k+2 : ℝ)) by ring,
    Real.sin_two_mul,div_eq_iff nz]
  ring

@[instance_reducible] def spinHalfPairing : ExactPairing (D.spinHalf hk) (D.spinHalf hk) :=
  D.recoupling.linePairing _ ((allows_vacuum k _ _).mpr rfl) (D.vacuum_ne_zero _)

theorem spinHalf_loop :
    letI := D.spinHalfPairing hk
    η_ (D.spinHalf hk) (D.spinHalf hk) ≫ ε_ (D.spinHalf hk) (D.spinHalf hk) =
      -(fusionFPDim ℂ (D.spinHalf hk) : ℂ) • 𝟙 (𝟙_ D.Category) := by
  let := D.spinHalfPairing hk
  let b : Weight k := ⟨1,by omega⟩
  have eq : (D.F b b b b 0 0)⁻¹ = -(qdim k b : ℂ) := by
    apply mul_right_cancel₀ (D.vacuum_ne_zero b)
    rw [inv_mul_cancel₀ (D.vacuum_ne_zero b),neg_mul,D.vacuum]
    simp [b]
  rw [show fusionFPDim ℂ (D.spinHalf hk) = qdim k b from D.line_fpDim b]
  apply from_line_ext
  change component ((channels k).lineCup b (D.F b b b b 0 0)⁻¹ ≫
    (channels k).lineCap b) (channels k).unit (channels k).unitGenerator =
    -(qdim k b : ℂ) • (channels k).unitGenerator
  rw [component_comp,lineCup_generator,map_smul,
    lineCap_generator _ b ((allows_vacuum k b b).mpr rfl),eq]

theorem ade_moduleGraph (M : Type*) [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction D.Category M] [LinearModuleCategory D.Category M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=D.Category) (M:=M)) :
    IsADEModuleGraph M (D.spinHalf hk) (k+2) := by
  let := D.spinHalfPairing hk
  exact (D.spinHalf_generator hk).ade_moduleGraph M ss irr (by omega) (D.spinHalf_dim hk)
    (D.spinHalf_loop hk)

end RecouplingData

namespace SU2
variable {k : ℕ}

/-- At every positive level the fusion graph of an indecomposable nonzero
finite semisimple module category under the spin-half action has type
A, D or E and Coxeter number k+2. -/
theorem ade_moduleGraph (hk : 1 ≤ k) (M : Type*) [Category* M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction (SU2 k) M] [LinearModuleCategory (SU2 k) M ℂ]
    [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M)) :
    IsADEModuleGraph M (line k ⟨1,by omega⟩) (k+2) :=
  (data k).ade_moduleGraph hk M ss irr

end SU2
end CatLib.SlTwo
