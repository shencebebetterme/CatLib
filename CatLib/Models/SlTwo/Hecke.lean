/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:28:28 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.TensorPower
public import CatLib.BraidGroup.Representation.Basic.Properties
public import CatLib.BraidGroup.Hecke.RescaleBraid
public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.SlTwo.FundamentalPhase
public import CatLib.FusionCategory.FusionChannels.LineProduct

/-! # The Hecke action on fundamental tensor powers in SU(2)ₖ

In the symmetric gauge the two exchange eigenvalues are s and −s⁻³,
where s = exp(π i / (2(k+2))). At level one only the vacuum survives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace FusionChannels

/-- A quadratic relation on all output channels holds on the entire product. -/
theorem line_crossing_quadratic {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (N : FusionChannels I) (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → K) (i : I) {a b : K}
    (h : ∀ c, N.allows i i c → R i i c * R i i c = a * R i i c + b) :
    let f := N.crossingHom R (GradedVec.line K i) (GradedVec.line K i)
    f ≫ f = a • f + b • 𝟙 _ := by
  apply N.lineTensor_hom_ext
  intro c hc
  simp only [component_add_apply, component_smul_apply, component_comp, component_id,
    lineTensorGenerator, N.crossingHom_pure symm, map_smul, smul_smul, h c hc, add_smul]

end FusionChannels

namespace SlTwo
open Racah
variable {k : ℕ} (hk : 1 ≤ k)
local notation "x" => (⟨1, by omega⟩ : Weight k)

/-- The allowed exchange eigenvalues, including the level-one boundary. -/
theorem fundamental_crossing (c : Weight k) (hc : (channels k).allows x x c) :
    crossing k x x c = if c.val = 0 then -phase k (-6) else phase k 2 := by
  rw [crossing_eq_phase hc]
  rw [allows_one_iff hk] at hc
  have : c.val = 0 ∨ c.val = 2 := by simp only at hc; omega
  rcases this with h | h <;> norm_num [h, cas]

theorem fundamental_phase_product (k : ℕ) :
    phase k 2 * phase k (-6) = (qPhase k 1)⁻¹ := by
  rw [← phase_add, ← phase_four, ← phase_neg]
  norm_num

theorem fundamental_phase_square (k : ℕ) :
    phase k 2 * phase k 2 = qPhase k 1 := by
  rw [← phase_add, ← phase_four]
  norm_num

/-- The fundamental crossing satisfies the skein relation with the original
braiding of the recoupling model. -/
theorem fundamental_skein (D : RecouplingData k) :
    let B := β_ (D.line x) (D.line x)
    B.hom - (qPhase k 1)⁻¹ • B.inv = (phase k 2 - phase k (-6)) • 𝟙 _ := by
  let B := β_ (D.line x) (D.line x)
  have e : B.hom ≫ B.hom =
      (phase k 2 - phase k (-6)) • B.hom + (qPhase k 1)⁻¹ • 𝟙 _ := by
    apply (channels k).line_crossing_quadratic (channels_symmetric k) (crossing k) x
    intro c hc
    rw [fundamental_crossing hk c hc, ← fundamental_phase_product]
    split <;> ring
  have t := congrArg (· ≫ B.inv) e
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Preadditive.add_comp,
    Linear.smul_comp, Iso.hom_inv_id, Linear.smul_comp, Category.id_comp] at t
  exact sub_eq_iff_eq_add.mpr t

namespace SU2

local notation "V" => line k x
local notation "A" => phase k 2 - phase k (-6)
local notation "B" => (qPhase k 1)⁻¹

/-- The type A Hecke algebra acts via the braiding of the fundamental object. -/
def fundamentalHecke (n : ℕ) : HeckeAlgebra ℂ A B n →ₐ[ℂ]
    End (InvolutiveCrossing.power (tensorRight V) (𝟙_ (SU2 k)) n) :=
  ArtinBraid.heckeAction (fundamental_skein hk (data k)) _ n

@[simp] theorem fundamentalHecke_T (n : ℕ) (i : Fin (n-1)) :
    (fundamentalHecke hk n (HeckeAlgebra.T A B i)).asHom =
      (ArtinBraid.crossing V (𝟙_ (SU2 k)) n i).hom :=
  ArtinBraid.heckeAction_T (fundamental_skein hk (data k)) _ n i

/-- The action agrees on arbitrary braids, including negative crossings. -/
theorem fundamentalHecke_braid (n : ℕ) (g : ArtinBraid.GroupOn n) :
    letI : Invertible B := invertibleOfNonzero (inv_ne_zero (qPhase_ne_zero k 1))
    (fundamentalHecke hk n (HeckeAlgebra.braid A B n g)).asHom =
      (ArtinBraid.action V (𝟙_ (SU2 k)) n g).asIso.hom := by
  let : Invertible B := invertibleOfNonzero (inv_ne_zero (qPhase_ne_zero k 1))
  exact ArtinBraid.heckeAction_braid (fundamental_skein hk (data k)) _ n g

/-- Rescale the crossing by s so that the two roots become q and −q⁻¹,
the quantum group normalization of the Hecke algebra. -/
def fundamentalJimboEquiv (n : ℕ) :
    HeckeAlgebra ℂ (qPhase k 1 - (qPhase k 1)⁻¹) 1 n ≃ₐ[ℂ] HeckeAlgebra ℂ A B n :=
  HeckeAlgebra.rescale (Units.mk0 (phase k 2) (Complex.exp_ne_zero _))
    (by simp only [Units.val_mk0, mul_sub, fundamental_phase_square, fundamental_phase_product])
    (by simp only [Units.val_mk0, fundamental_phase_square, mul_inv_cancel₀ (qPhase_ne_zero k 1)])

def fundamentalJimbo (n : ℕ) : HeckeAlgebra ℂ (qPhase k 1 - (qPhase k 1)⁻¹) 1 n →ₐ[ℂ]
    End (InvolutiveCrossing.power (tensorRight V) (𝟙_ (SU2 k)) n) :=
  (fundamentalHecke hk n).comp (fundamentalJimboEquiv (k := k) n).toAlgHom

@[simp] theorem fundamentalJimbo_T (n : ℕ) (i : Fin (n-1)) :
    (fundamentalJimbo hk n (HeckeAlgebra.T (qPhase k 1 - (qPhase k 1)⁻¹) 1 i)).asHom =
      phase k 2 • (ArtinBraid.crossing V (𝟙_ (SU2 k)) n i).hom := by
  rw [fundamentalJimbo, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fundamentalJimboEquiv,
    HeckeAlgebra.rescale_T, map_smul]
  exact congrArg (phase k 2 • ·) (fundamentalHecke_T hk n i)

attribute [local instance] invertibleOne

/-- The normalized action differs by exactly the writhe character. -/
theorem fundamentalJimbo_braid (n : ℕ) (g : ArtinBraid.GroupOn n) :
    (fundamentalJimbo hk n (HeckeAlgebra.braid (qPhase k 1 - (qPhase k 1)⁻¹) 1 n g)).asHom =
      phase k 2 ^ (ArtinBraid.writhe n g).toAdd •
        (ArtinBraid.action V (𝟙_ (SU2 k)) n g).asIso.hom := by
  let : Invertible B := invertibleOfNonzero (inv_ne_zero (qPhase_ne_zero k 1))
  rw [fundamentalJimbo, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, fundamentalJimboEquiv,
    HeckeAlgebra.rescale_braid, map_smul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  exact congrArg (phase k 2 ^ (ArtinBraid.writhe n g).toAdd • ·)
    (fundamentalHecke_braid hk n g)

/-- The same comparison on the right-associated powers used by `BraidRep.rep`. -/
theorem fundamentalJimbo_rep (n : ℕ) (g : ArtinBraid.GroupOn n) :
    (fundamentalJimbo hk n (HeckeAlgebra.braid (qPhase k 1 - (qPhase k 1)⁻¹) 1 n g)).asHom ≫
      (tensorPowerIso V n).hom =
      phase k 2 ^ (ArtinBraid.writhe n g).toAdd •
        ((tensorPowerIso V n).hom ≫ (BraidRep.rep V n g).asIso.hom) := by
  rw [fundamentalJimbo_braid, Linear.smul_comp, tensorPowerIso_action_hom]

end SU2
end SlTwo
end CatLib
