/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:14:20 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Boson
public import CatLib.FusionCategory.TwoSummandAlgebra.Braided

/-! # The exceptional connected étale algebra of G₂ at level three

The multiplication uses only the ribbon trace, rigidity, and the
three-strand braid action. No conformal embedding is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open Category BraidedCategory MonoidalLinear ThreeStrands
open scoped Classical

theorem distinct : ¬ Nonempty (J ≅ 𝟙_ S) := by
  rintro ⟨e⟩
  have h : labels 5 = labels 0 := by
    simpa only [J,line,SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨e ≪≫ unitIso.symm⟩
  exact (by decide : (5:I) ≠ 0) (labels.injective h)

namespace Channels
variable (c : Channels)

def cap := c.invariant.choose

theorem cap_ne : c.cap ≠ 0 := c.invariant.choose_spec.1

theorem cap_fixed : (β_ J J).hom ≫ c.cap = c.cap := c.invariant.choose_spec.2.1

theorem scalar :
    c.proj 5 ▷ J ≫ c.cap = (α_ J J J).hom ≫ J ◁ c.proj 5 ≫ c.cap :=
  TwoSummandAlgebra.scalar _ _ c.cap_fixed c.symmetric.2 (c.nonzero c.cap_ne) trivalent

theorem vector :
    c.cap ▷ J ≫ (λ_ J).hom + c.proj 5 ▷ J ≫ c.proj 5 =
      (α_ J J J).hom ≫ (J ◁ c.cap ≫ (ρ_ J).hom + J ◁ c.proj 5 ≫ c.proj 5) :=
  TwoSummandAlgebra.vector _ _ c.cap_fixed c.symmetric.2 c.invariant.choose_spec.2.2

def algebra : Mon S :=
  letI := TwoSummandAlgebra.algebra c.cap (c.proj 5) c.scalar c.vector
  ⟨(𝟙_ S) ⊞ J⟩

theorem connected : IsConnectedEtaleAlgebraObject ℂ c.algebra.X :=
  TwoSummandAlgebra.connectedEtale _ _ c.cap_fixed c.symmetric.2 distinct c.cap_ne c.scalar c.vector

end Channels

def A₁ : Mon S := channels.some.algebra

theorem etale : IsConnectedEtaleAlgebraObject ℂ A₁.X := channels.some.connected

theorem carrier : A₁.X = ((𝟙_ S) ⊞ J) := rfl

theorem algebra_dim : fusionFPDim ℂ A₁.X = 2+δ := by
  let _ := SimpleClass.fintype ℂ S
  have h : fusionFPDim ℂ A₁.X = fusionFPDim ℂ (𝟙_ S) + fusionFPDim ℂ (line 5) :=
    fusionFPDim_bicone ℂ (BinaryBiproduct.bicone (𝟙_ S) J) biprod.total
  rw [h,fusionFPDim_unit,fp,show dim 5 = 1+δ from rfl]
  ring

end CatLib.WZW.ExceptionalThree
