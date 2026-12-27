/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:21:28 +08:00
-/
module

public import CatLib.Models.SlTwo.E6Hexagon
public import CatLib.FusionCategory.FusionChannels.FixedTree
public import CatLib.FusionCategory.TwoSummandAlgebra.Braided

/-! # The E₆ algebra in SU(2) at level ten

The two nontrivial multiplication channels are the projections from
the tensor square of weight six to the vacuum and to weight six.
The recoupling fixed vector sets their relative normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E6
open CategoryTheory MonoidalCategory Limits FusionChannels
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 4096

local notation "N" => channels 10

abbrev J := line 10 6
def q : J ⊗ J ⟶ 𝟙_ (SU2 10) := scale • (N).lineProj 6 6 0
def p : J ⊗ J ⟶ J := (N).lineProj 6 6 6

theorem cap_fixed : (β_ J J).hom ≫ q = q := by
  rw [q,Linear.comp_smul]
  have h := (N).crossing_lineProj (channels_symmetric 10) (crossing 10) 6 6 0
  rw [crossing_unit,one_smul] at h
  exact congrArg (scale • ·) h

theorem product_fixed : (β_ J J).hom ≫ p = p := by
  have h := (N).crossing_lineProj (channels_symmetric 10) (crossing 10) 6 6 6
  rw [crossing_six,one_smul] at h
  exact h

theorem cap_nonzero : q ≠ 0 := by
  apply smul_ne_zero scale_ne
  intro z
  have e := (N).lineIncl_proj (k:=ℂ) 6 6 0
  rw [z,comp_zero,ite_eq_left (by decide)] at e
  exact id_nonzero (line 10 0) e.symm

theorem scalar_assoc : p ▷ J ≫ q = (α_ J J J).hom ≫ J ◁ p ≫ q := by
  rw [q,Linear.comp_smul,Linear.comp_smul,Linear.comp_smul]
  exact congrArg (scale • ·)
    ((N).scalar_of_fixed (data 10).recoupling 6 (by decide) (by decide) scalar)

theorem vector_assoc : q ▷ J ≫ (λ_ J).hom + p ▷ J ≫ p =
    (α_ J J J).hom ≫ (J ◁ q ≫ (ρ_ J).hom + J ◁ p ≫ p) := by
  rw [q,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.smul_comp]
  have l : (λ_ J).hom = (N).lineProj 0 6 6 := (N).leftUnitorHom_line 6
  have r : (ρ_ J).hom = (N).lineProj 6 0 6 := (N).rightUnitorHom_line 6
  rw [l,r]
  exact (N).vector_of_fixed (data 10).recoupling 6 (by decide) (by decide) scale fixed

def algebra : Mon (SU2 10) :=
  let := TwoSummandAlgebra.algebra q p scalar_assoc vector_assoc
  ⟨(𝟙_ (SU2 10)) ⊞ J⟩

theorem etale : IsConnectedEtaleAlgebraObject ℂ algebra.X := by
  apply TwoSummandAlgebra.connectedEtale q p cap_fixed product_fixed _ cap_nonzero scalar_assoc vector_assoc
  rintro ⟨e⟩
  let := FusionCategory.simpleUnit (C:=SU2 10) ℂ
  have h : labels 10 6 = labels 10 0 := SimpleClass.of_eq_iff.mpr ⟨e⟩
  exact (by decide : (6 : I) ≠ 0) ((labels 10).injective h)

end CatLib.SlTwo.SU2.E6
