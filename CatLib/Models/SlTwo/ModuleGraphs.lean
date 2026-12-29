/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:47:17 +08:00
-/
module

public import CatLib.Models.SlTwo.PieriTower
public import CatLib.Models.SlTwo.SU2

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

/-- The homogeneous lines form the alcove Schur family. -/
def generators : SchurGenerators ℂ (Weight k) D.Category :=
  SchurGenerators.ofFullyFaithful ℂ (𝟭 D.Category) (Functor.FullyFaithful.id _)
    D.line D.labels (fun i => (SimpleClass.repOfIso (D.line i)).symm)
    (split_of_isAlgClosed D.Category ℂ) (IsMultifusionCategory.semisimple (k := ℂ))

variable (hk : 1 ≤ k)

/-- The weight-one tensor graph of every recoupling realization is the alcove path. -/
theorem pieri : Pieri D.generators (D.spinHalf hk) hk where
  zero := ⟨Iso.refl _⟩
  one := ⟨Iso.refl _⟩
  step c b := by
    change Module.finrank ℂ (D.line c ⟶ D.line b ⊗ D.line ⟨1,by omega⟩) = _
    rw [D.line_multiplicity, fusion_comm]
    change table k _ b c = _
    rw [fundamental_rule hk]
    split_ifs <;> omega

theorem spinHalf_generator : IsTensorGenerator (D.spinHalf hk) :=
  (D.pieri hk).generator

theorem spinHalf_dim :
    fusionFPDim ℂ (D.spinHalf hk) = 2 * Real.cos (Real.pi / (k+2 : ℕ)) :=
  (D.pieri hk).dim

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
