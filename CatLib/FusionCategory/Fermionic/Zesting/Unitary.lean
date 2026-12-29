/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:38:21 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Dagger
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse

/-! # Orthogonal resolutions and positivity on the zested category -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type 1} [Category.{0} C] [UnitaryBraidedFusionCategory C] {f : C}
    {L : C → Prop} [Gluing L] {hf : L f}
variable (nd : IsMugerNondegenerate C)
open DeligneTensorProduct
set_option synthInstance.maxSize 4096

open UnitaryMonoidalCategory DaggerCategory
variable (hf)
open Piece

def frame : DaggerFrame (label hf) := by
  let A := DaggerFrame.ofFusion C
  let e (i : SimpleClass C) : (label hf i ⟶ label hf i) ≃ₗ[ℂ] (i.rep ⟶ i.rep) :=
    { toFun := Piece.hom
      invFun := fun g => Piece.lift (X := label hf i) (Y := label hf i) g
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine {
    scalar := fun i => (e i).trans (A.scalar i)
    restore := fun i g => Piece.ext (A.restore i (Piece.hom g))
    disjoint := fun h g => Piece.ext (A.disjoint h (Piece.hom g))
    index := fun X => A.index X.obj
    label := fun X => A.label X.obj
    parts := fun X => {
      proj := fun i => lift ((A.parts X.obj).proj i)
      incl := fun i => lift ((A.parts X.obj).incl i)
      self := fun i => Piece.ext ((A.parts X.obj).self i)
      other := fun h => Piece.ext ((A.parts X.obj).other h)
      total := ?_ }
    adjoint := fun X i => Piece.ext (A.adjoint X.obj i) }
  apply (ff hf).map_injective
  rw [Functor.map_sum]
  exact (A.parts X.obj).total

@[instance_reducible] def unitaryFusion : UnitaryFusionCategory (Total hf nd) := by
  letI : ∀ X Y : Mat_ (Piece hf), FiniteDimensional ℂ (X ⟶ Y) :=
    fun (X Y : Total hf nd) => LocallyFinite.hom_finite (k := ℂ) (C := Total hf nd) X Y
  exact { cstar := (frame hf).matrixFrame.cstar
          unitaryMonoidal := AdditiveEnvelope.matrixUnitary }

@[instance_reducible] def unitaryBraided (hf : IsFermion f) (nd : IsMugerNondegenerate C) : UnitaryBraidedFusionCategory (Total hf nd) := by
  let := unitaryFusion hf nd
  exact { toBraidedFusionCategory := BraidedFusionCategory.ofExisting ℂ (Total hf nd)
          cstar := (unitaryFusion hf nd).cstar
          unitaryMonoidal := (unitaryFusion hf nd).unitaryMonoidal
          braiding_unitary := Unitary.automatic_braiding (C := Total hf nd) }

end CatLib.Fermionic.Zest
