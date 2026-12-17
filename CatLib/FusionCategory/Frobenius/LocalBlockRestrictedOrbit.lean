/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:53:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockRestrictedMatrix

/-! # The restricted dimension of an orbit in a multifusion block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits BlockMorita
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} (u : Retract U (𝟙_ A)) (v : Retract V (𝟙_ A))
local notation "B" => Block u u
local notation "M" => Block u v
local notation "P" => block u v

open FusionCenter

/-- Objects that are summands of X times an object of E. -/
def rightOrbit (X : A) (E : ObjectProperty A) : ObjectProperty A :=
  fun K => ∃ W, E W ∧ Nonempty (Retract K (X ⊗ W))

instance (X : A) (E : ObjectProperty A) : (rightOrbit X E).IsStableUnderRetracts where
  of_retract r h := by
    obtain ⟨W,hW,⟨s⟩⟩ := h
    exact ⟨W,hW,⟨r.trans s⟩⟩

attribute [local instance 2000] RightRigidCategory.rightDual
variable [Simple U] [Simple V]

omit [Simple U] in
theorem rightOrbit_supported {J : A} (hj : block u v J) {E : ObjectProperty A}
    (he : E ≤ block u u) : rightOrbit (Jᘁ : A) E ≤ block v u := by
  rintro K ⟨W,hW,⟨r⟩⟩
  exact block_of_retract v u r (tensor_mem_block v u (dual_row v hj.2) (he _ hW).2)

variable (J : A) [Simple J] (hj : block u v J)
  (E : ObjectProperty A) [E.IsStableUnderRetracts] [ObjectProperty.TensorLE E E E]

omit [Simple J] in
theorem rightOrbit_back (h : E (J ⊗ Jᘁ)) (K : A) (hk : rightOrbit (Jᘁ : A) E K) :
    E (J ⊗ K) := by
  obtain ⟨W,hW,⟨r⟩⟩ := hk
  exact E.prop_of_retract ((r.map (tensorLeft J)).trans (Retract.ofIso (α_ J (Jᘁ : A) W).symm))
    (ObjectProperty.prop_tensor h hW)

include hj in
/-- Tensoring by J and by its right dual compares E with J*E,
since the product JJ* belongs to E. -/
theorem restricted_orbit (he : E ≤ block u u) (h : E (J ⊗ Jᘁ)) :
    restrictedDimension u u E = restrictedDimension v u (rightOrbit (Jᘁ : A) E) := by
  have hu : block u u U := ⟨unit_row ℂ u,(columnUnit ℂ u).property⟩
  exact restricted_transport u v E (rightOrbit (Jᘁ : A) E) u J hj he
    (rightOrbit_supported u v hj he) (rightOrbit_back J E h)
    (fun W hW => ⟨W,hW,⟨Retract.refl _⟩⟩)
    ⟨SimpleClass.of U,block_of_retract u u (Retract.ofIso (SimpleClass.repOfIso U)) hu⟩

include hj in
/-- Membership of K* in J*E is detected by the internal Hom [K,J].
For the reverse implication dualize the restricted counit splitting. -/
theorem rightOrbit_iff (h : E (J ⊗ Jᘁ)) (K : A) (hk : column v K) :
    rightOrbit (Jᘁ : A) E (Kᘁ : A) ↔ E (J ⊗ Kᘁ) := by
  refine ⟨rightOrbit_back J E h _,fun a => ?_⟩
  let d := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) J).some
  let r := LocalTrace.splitRight hj hk (HasRightDual.exact (X := J)) (reversePairing d)
  let b : Retract (Kᘁ : A) (((K ⊗ Jᘁ) ⊗ J)ᘁ : A) :=
    ⟨r.rᘁ,r.iᘁ,by rw [← comp_rightAdjointMate,r.retract,rightAdjointMate_id]⟩
  let e := rightDualTensorIso (K ⊗ Jᘁ) J ≪≫ whiskerLeftIso (Jᘁ : A)
    (rightDualTensorIso K (Jᘁ : A) ≪≫ whiskerRightIso d.symm (Kᘁ : A))
  exact ⟨J ⊗ Kᘁ,a,⟨b.trans (Retract.ofIso e)⟩⟩

end CatLib.Frobenius.LocalBlock
