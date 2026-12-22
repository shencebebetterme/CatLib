/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:48:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Representation
public import CatLib.FusionCategory.Pointed.Bitransitive.Detect

/-! # The right stabilizer bounds the image of the canonical representation subcategory -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits FusionCenter
open scoped MonoidalLeftAction MonoidalRightAction Classical
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
  Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096

universe u v

theorem MoritaModule.right_stabilizer {k : Type*} [Field k]
    {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (A : MoritaModule k C D) (Z : Center C) (m : A.carrier) [Simple m]
    (h : IsSumOfTensorUnits Z.1) (Y : D) [Simple Y] [Simple (m ⊙ᵣ Y)]
    (i : Y ⟶ (A.transport.equiv.functor.obj Z).1) (ni : i ≠ 0) :
    Nonempty (m ⊙ᵣ Y ≅ m) := by
  let := A.rightLinear
  let := mono_of_nonzero_from_simple ni
  let : Mono i.mop := (mopEquiv D).functor.map_mono i
  obtain ⟨T⟩ := A.dual.selected_translation
  obtain ⟨n,⟨e⟩⟩ := h
  let J := actionRight C m
  let := ActionEnd.additiveRight k C A.carrier m
  let U : J.obj (⨁ fun _ : Fin n => 𝟙_ C) ≅ ⨁ fun _ : Fin n => m :=
    J.mapBiproduct _ ≪≫ biproduct.mapIso (fun _ => λₗ[C] m)
  let p : m ⊙ᵣ Y ⟶ ⨁ fun _ : Fin n => m :=
    (actionRight Dᴹᵒᵖ m).map i.mop ≫ (T.iso Z m).inv ≫ J.map e.hom ≫ U.hom
  have mp : Mono p := by unfold p; infer_instance
  by_contra ne
  apply Simple.not_isZero (m ⊙ᵣ Y)
  apply IsZero.of_mono_eq_zero p
  apply biproduct.hom_ext
  intro j
  rw [zero_comp]
  by_contra nz
  let := isIso_of_hom_simple nz
  exact ne ⟨asIso (p ≫ biproduct.π _ j)⟩

end CatLib
