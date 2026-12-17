/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.CentralEnd
public import CatLib.Classification.RankTwo.Center.InductionGram
public import CatLib.Classification.RankTwo.Pivotal.Spherical
public import CatLib.TensorCategory.Sphericalization.SphericalExtension

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Classical

namespace CatLib.RankTwo

export CatLib.FusionCenter
  (map_ext_simple exists_component_on_simples natTransSimpleEquiv inductionEnd inductionEndEquiv)

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [FusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Fintype (SimpleClass C)]

namespace Presentation

/-- At rank two the end splits as the two summands of the central induction formula. -/
def inductionEndIso (P : Presentation k C) (V : C) : inductionEnd V ≅ P.kernelObj V := by
  classical
  let e := fusionUnitClass (C := C) k
  let W (i : SimpleClass C) := (i.rep ⊗ V) ⊗ i.repᘁ
  have h : (Finset.univ : Finset (SimpleClass C)) = {e, P.x} := by
    ext i
    simp [e, P.labels i]
  have ne : e ≠ P.x := P.ne_unit.symm
  have hr : Fintype.card (SimpleClass C) = 2 := by
    change Finset.univ.card = _
    rw [h, Finset.card_pair ne]
  let b : BinaryBicone (W e) (W P.x) := {
    pt := ⨁ W
    fst := biproduct.π W e
    snd := biproduct.π W P.x
    inl := biproduct.ι W e
    inr := biproduct.ι W P.x
    inl_snd := biproduct.ι_π_ne W ne
    inr_fst := biproduct.ι_π_ne W ne.symm }
  have total := biproduct.total (f := W)
  rw [h, Finset.sum_pair ne] at total
  let e₀ := fusionUnitClassRepIso (C := C) k
  let u : W e ≅ V := tensorIso (whiskerRightIso e₀ V ≪≫ λ_ V)
    ((object_selfDual k hr e.rep).some.symm ≪≫ e₀) ≪≫ ρ_ V
  let x := whiskerLeftIso (P.x.rep ⊗ V) (object_selfDual k hr P.x.rep).some.symm
  exact biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b total) ≪≫ biprod.mapIso u x

end Presentation

end CatLib.RankTwo
