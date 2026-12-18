/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:21:02 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.TrivialImage
public import CatLib.TensorCategory.ExactSequence.Centrality.Trivial
public import CatLib.FusionCategory.Center.UnitHalfBraiding

/-! # Canonical interchange with integrals -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Abelian.hasFiniteBiproducts
open TensorIdentityAut
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

section
variable {T S : C}

include k in
theorem exists_crossing (h : IsSumOfTensorUnits T) :
    ∃ b : HalfBraiding T, IsSumOfTensorUnits (C := Center C) ⟨T,b⟩ := by
  obtain ⟨n,⟨e⟩⟩ := h
  let V := fun _ : Fin n => 𝟙_ (Center C)
  let i : (⨁ V : Center C).1 ≅ T := (Center.forget C).mapBiproduct V ≪≫ e.symm
  exact ⟨_, (IsSumOfTensorUnits.sum (V := V) fun _ => IsSumOfTensorUnits.unit).iso
    (transportCenterIso (⨁ V) i)⟩

/-- The unique crossing with a trivial object that moves each vector through unchanged. -/
def swap (h : IsSumOfTensorUnits T) (Y : C) : Y ⊗ T ≅ T ⊗ Y :=
  ((exists_crossing k h).choose.β Y).symm

@[reassoc] theorem swap_right (h : IsSumOfTensorUnits T) {Y Z : C} (f : Y ⟶ Z) :
    f ▷ T ≫ (swap k h Z).hom = (swap k h Y).hom ≫ T ◁ f := by
  apply (cancel_mono (swap k h Z).inv).mp
  rw [assoc, Iso.hom_inv_id, comp_id, assoc]
  have hn : T ◁ f ≫ (swap k h Z).inv = (swap k h Y).inv ≫ f ▷ T :=
    (exists_crossing k h).choose.naturality f
  rw [hn, Iso.hom_inv_id_assoc]

@[reassoc] theorem swap_left (t : IsSumOfTensorUnits T) (s : IsSumOfTensorUnits S)
    (f : T ⟶ S) (Y : C) :
    Y ◁ f ≫ (swap k s Y).hom = (swap k t Y).hom ≫ f ▷ Y := by
  let Z : Center C := ⟨T,(exists_crossing k t).choose⟩
  let W : Center C := ⟨S,(exists_crossing k s).choose⟩
  have full : Function.Surjective ((Center.forget C).map (X := Z) (Y := W)) := by
    apply (exists_crossing k t).choose_spec.matrix _ (exists_crossing k s).choose_spec
    intro g
    obtain ⟨r,hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective (End.of g)
    refine ⟨r • 𝟙 _,?_⟩
    rw [Functor.map_smul,(Center.forget C).map_id]
    exact congrArg End.asHom hr
  obtain ⟨g,hg⟩ := full f
  have hn : f ▷ Y ≫ (swap k s Y).inv = (swap k t Y).inv ≫ Y ◁ f := by
    rw [← hg]
    exact g.comm Y
  apply (cancel_mono (swap k s Y).inv).mp
  rw [assoc,Iso.hom_inv_id,comp_id,assoc,hn,Iso.hom_inv_id_assoc]

end

variable [IsAlgClosed k] {D : C} (d : IsTensorInvertible D)
  {t : 𝟙_ C ⟶ (I.obj D).1} (h : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t)

/-- Formulas (6.4)–(6.6) with the dual block still arbitrary. -/
def interchange (X Y : C) : Y ⊗ X ⟶ (X ⊗ Y) ⊗ D :=
  Y ◁ projection k a t X ≫ (α_ _ _ _).inv ≫
    (swap k (integration_trivial k a t h d X) Y).hom ▷ D ≫ (inclusion k a t X ▷ Y) ▷ D

@[reassoc] theorem interchange_first {X X' : C} (f : X ⟶ X') (Y : C) :
    Y ◁ f ≫ interchange k a d h X' Y =
      interchange k a d h X Y ≫ (f ▷ Y) ▷ D := by
  unfold interchange
  rw [← whiskerLeft_comp_assoc, projection_natural, whiskerLeft_comp, assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, swap_left (t := integration_trivial k a t h d X),
    comp_whiskerRight, assoc, ← comp_whiskerRight (passage k a t f ▷ Y), ← comp_whiskerRight (passage k a t f),
    passage_inclusion, comp_whiskerRight, comp_whiskerRight]
  simp only [assoc]

@[reassoc] theorem interchange_second (X : C) {Y Y' : C} (f : Y ⟶ Y') :
    f ▷ X ≫ interchange k a d h X Y' =
      interchange k a d h X Y ≫ (X ◁ f) ▷ D := by
  unfold interchange
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, swap_right, comp_whiskerRight, assoc,
    ← comp_whiskerRight, whisker_exchange, comp_whiskerRight]
  simp only [assoc]

end CatLib.FusionCenter.Integrals
