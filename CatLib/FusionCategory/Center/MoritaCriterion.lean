/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:26:20 +08:00
-/
module

public import CatLib.FusionCategory.Center.OrbitMorita
public import CatLib.FusionCategory.Center.UnderlyingBimodules

/-! # The Drinfeld center detects categorical Morita equivalence

Over an algebraically closed field of characteristic zero the equivalence
`C ∼ B ↔ Z(C) ≃ᵇʳ Z(B)` holds for fusion categories. The converse uses
an indecomposable component of modules over the underlying algebra of
`E(I_B(𝟙))`. The action on this component contains all central translations.
See EGNO, *Tensor Categories*, Theorem 8.12.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits MonoidalLeftAction
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [FusionCategory k C] {B : Type*} [Category* B] [FusionCategory k B]
attribute [local instance] FusionCenter.centerRigid

/-- A braided equivalence `E : Z(B) ≃ Z(C)` constructs a categorical Morita witness
on an orbit of right modules over `U E I_B(𝟙)`. -/
theorem LinearBraidedEquivalence.moritaOfCenters (E : LinearBraidedEquivalence k (Center B) (Center C)) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B := by
  let L := FusionCenter.transportedAlgebra E
  let A := (Center.forget C).mapMon.obj L
  let M := RightModules A.X
  let := FusionCategory.center k C
  let h := FusionCenter.transportedAlgebra_lagrangian E
  let comm : IsCommMonObj L.X := h.1.1.1
  let data := FusionCenter.transportedUnderlying_modules k E
  let : FiniteAbelianCategory k M := data.1
  let s : SimpleClass M := Classical.choice (FusionCenter.transportedUnderlying_nonempty_simples k E)
  let F := FusionCenter.transportedModuleAction E
  let K := FusionCenter.transportedAlgebraModules E
  let H := CentralAlgebra.actionFamily L
  apply morita_of_orbit_action k data.2.1 s F
  · exact fun b => CentralAlgebra.action_closed L h.1.1.2 (simpleSupport (simpleActionOrbit C s))
      ((simpleActionOrbit.stable (C := C) data.2.1 s).action_closed data.2.1) (K.functor.obj b)
  · intro Z
    let Y := (rightModuleMonad L.X).free.obj Z
    exact ⟨K.inverse.obj Y, ⟨H.mapIso (K.counitIso.app Y) ≪≫ CentralAlgebra.freeActionIso L Z⟩⟩
  · exact FusionCenter.globalFPDim_of_center_equivalence k E.equiv

/-- Two fusion categories over an algebraically closed field of characteristic
zero are categorically Morita equivalent exactly when their Drinfeld centers
are linearly braided tensor equivalent. -/
theorem categoricallyMoritaEquivalent_iff_equivalentCenters :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B ↔ HaveEquivalentCenters k C B := by
  refine ⟨AreCategoricallyMoritaEquivalent.equivalentCenters, fun h => ?_⟩
  obtain ⟨E⟩ := h.nonempty_linearBraidedEquivalence
  exact E.symm.moritaOfCenters

end CatLib
