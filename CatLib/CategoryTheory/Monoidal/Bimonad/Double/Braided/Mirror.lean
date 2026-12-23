/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:01:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Reverse

/-! # Right tensor realization of mirror-compatible augmentations -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Augmented
open scoped MonObj ComonObj
variable (A : Augmented C)
local notation "H" => A.T.obj (𝟙_ C)

def flip : @Augmented C _ (tensorReversal C) :=
  @Augmented.mk C _ (tensorReversal C) A.T (cop A.T) A.a.reverse

variable (p : regular C A)

include p in
theorem iso_u (X : C) : IsIso (A.a.u X).f := by
  let := p X
  exact A.T.forget.map_isIso (A.a.u X)

theorem u_sigma (X : C) :
    (A.a.u X).f ≫ (A.central p).data.s X = (A.a.v X).f := by
  let a := A.reg p
  exact congrArg A.T.forget.map ((a.comparison X).hom_inv_id_assoc (A.a.v X))

theorem u_product :
    (A.a.u H).f ≫ μ[(A.central p).X] = A.T.μ.app (𝟙_ C) := by
  let a := A.reg p
  exact congrArg A.T.forget.map
    ((a.comparison H).hom_inv_id_assoc (MonadAlgebras.action (A.T.free.obj (𝟙_ C))))

variable [BraidedCategory C]

def Mirror : Prop := ∀ X, (A.a.v X).f = (A.a.u X).f ≫ (β_ X H).inv

variable (b : A.Mirror)

include p b in
theorem flip_regular : @regular C _ (tensorReversal C) A.flip := by
  intro X
  change IsIso (A.a.v X)
  have : IsIso (A.T.forget.map (A.a.v X)) := by
    have := A.iso_u p X
    rw [Monad.forget_map,b X]
    infer_instance
  exact isIso_of_reflects_iso _ A.T.forget

def onRight : @CentralBialg C _ (tensorReversal C) :=
  @central C _ (tensorReversal C) A.flip (A.flip_regular p b)

theorem onRight_standard : RightAlgebra.Standard (A.onRight p b) := by
  intro X
  have i := @iso_u C _ (tensorReversal C) A.flip (A.flip_regular p b) X
  change IsIso (A.a.v X).f at i
  apply (cancel_epi (A.a.v X).f).mp
  have t : (A.a.v X).f ≫ (β_ X H).hom = (A.a.u X).f := by rw [b X,assoc,Iso.inv_hom_id,comp_id]
  exact (@u_sigma C _ (tensorReversal C) A.flip (A.flip_regular p b) X).trans t.symm

theorem onRight_mul :
    RightAlgebra.mul (A.onRight p b) = (β_ H H).hom ≫ μ[(A.central p).X] := by
  have i := @iso_u C _ (tensorReversal C) A.flip (A.flip_regular p b) H
  change IsIso (A.a.v H).f at i
  apply (cancel_epi (A.a.v H).f).mp
  apply (@u_product C _ (tensorReversal C) A.flip (A.flip_regular p b)).trans
  rw [b H,assoc,Iso.inv_hom_id_assoc,A.u_product p]
  rfl

theorem onRight_comul :
    RightAlgebra.comul (A.onRight p b) = Δ[(A.central p).X] := by
  change A.T.map (ρ_ (𝟙_ C)).inv ≫ _ = A.T.map (λ_ (𝟙_ C)).inv ≫ _
  rw [unitors_inv_equal]
  rfl

omit [BraidedCategory C] in
theorem central_hopf (l : LeftFusionInvertible A.T) (r : RightFusionInvertible A.T) :
    (A.central p).IsHopf :=
  let e := A.comparison p
  ((A.central p).criterion.1.trans (A.central p).criterion.2).mp
    ⟨(left_iff_iso e).mp l,(right_iff_iso e).mp r⟩

theorem onRight_hopf (l : LeftFusionInvertible A.T) (r : RightFusionInvertible A.T) :
    @CentralBialg.IsHopf C _ (tensorReversal C) (A.onRight p b) :=
  @central_hopf C _ (tensorReversal C) A.flip (A.flip_regular p b)
    (fun X Y => r Y X) (fun X Y => l Y X)

def rightRealization : Augmented C := by
  let B := A.onRight p b
  let := tensorReversal C
  exact B.realize.flip

def rightComparison : Comparison A.T (A.rightRealization p b).T := by
  let e := @comparison C _ (tensorReversal C) A.flip (A.flip_regular p b)
  exact ⟨@monadIso C _ (tensorReversal C) A.flip (A.flip_regular p b),
    fun X Y => by let := tensorReversal C; exact e.hom.tensor Y X,
    by let := tensorReversal C; exact e.hom.counit⟩

local notation "R₀" => Augmented.rightRealization A p b

theorem right_functor : (R₀).T.toFunctor = tensorRight H := rfl

theorem right_unit (X : C) :
    (R₀).T.η.app X = (ρ_ X).inv ≫ X ◁ η[(A.central p).X] := rfl

theorem right_mul (X : C) :
    (R₀).T.μ.app X = (α_ X H H).hom ≫ X ◁ RightAlgebra.mul (A.onRight p b) := rfl

open Functor.OplaxMonoidal

theorem right_one :
    Functor.OplaxMonoidal.η (R₀).T.toFunctor = (𝟙_ C) ◁ ε[(A.central p).X] ≫ (ρ_ (𝟙_ C)).hom := rfl

theorem right_delta (X Y : C) :
    δ (R₀).T.toFunctor X Y = (X ⊗ Y) ◁ Δ[(A.central p).X] ≫ tensorμ X Y H H := by
  have t : @CentralHopf.cross C _ (tensorReversal C) H H Y (β_ Y H).hom X = tensorμ X Y H H := by
    change (α_ _ _ _).inv ≫ (α_ _ _ _).hom ▷ H ≫
      (X ◁ (β_ Y H).hom) ▷ H ≫ (α_ _ _ _).inv ▷ H ≫ (α_ _ _ _).hom = _
    unfold tensorμ
    monoidal
  erw [← t,← A.onRight_standard p b,← A.onRight_comul p b]
  rfl

end Augmented
end CatLib.Bimonad
