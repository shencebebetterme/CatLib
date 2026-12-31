/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:32:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredFrames
public import CatLib.FusionCategory.Frobenius.DualSemisimple

/-! # Passing the transport equations to the dual coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Boundary groupCohomology ArtinBraid ColoredBraid Disk
variable {n a b c d i j r ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {I : Type} {J : Type*} {w : Fin n → J}

variable {ρ : Representation ℂ (GroupOf r n) V} {U : Module.End ℂ V}

def transposeEnd : Module.End ℂ V →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ V) where
  toFun A := A.dualMap
  map_add' A B := by ext q v; simp
  map_smul' a A := by ext q v; simp

theorem transposed (A B : Module.End ℂ V) :
    transposeEnd (A * B) = transposeEnd B * transposeEnd A := rfl

def contragredient :
    (Module.End ℂ V)ˣ →* (Module.End ℂ (Module.Dual ℂ V))ˣ where
  toFun a := {
    val := transposeEnd a.inv
    inv := transposeEnd a.val
    val_inv := by rw [← transposed,a.val_inv]; rfl
    inv_val := by rw [← transposed,a.inv_val]; rfl }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem Framed.dual (h : Framed ρ f U) : ∃ A, Framed ρ.dual f A := by
  obtain ⟨u,rfl⟩ := h.unit
  refine ⟨_,⟨(contragredient u).isUnit,?_⟩⟩
  intro i j ij jn
  have c : Commute (ρ.toHomUnits ((ordered r n).t i j))
      (ρ.toHomUnits (split (ordered r n) f 0 i j) * u) :=
    Units.ext (h.fixes i j ij jn).eq
  have e := c.map contragredient
  rw [map_mul] at e
  exact congrArg Units.val e.eq

theorem Pairs.dual [FiniteDimensional ℂ V] (h : Pairs ρ) : Pairs ρ.dual := by
  intro a b c d ab bc cd dn
  have e (x y : GroupOf r n) : Spectrum.pair ρ.dual x y = (Spectrum.pair ρ x y).dual := by
    apply MonoidHom.ext
    intro g
    change (ρ ((evaluate x y g)⁻¹)).dualMap = (ρ (evaluate x y g⁻¹)).dualMap
    rw [map_inv (evaluate x y)]
  rw [e]
  exact Boundary.dual_semisimple (h ab bc cd dn)

theorem dual_continuous (h : PlaceContinuous κ.toRingHom ρ) :
    PlaceContinuous κ.toRingHom ρ.dual := (h.comp continuous_inv).map transposeEnd

end Association

end CatLib.Frobenius.Growth
