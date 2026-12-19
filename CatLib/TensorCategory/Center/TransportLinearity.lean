/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:23:39 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportPairs

/-! # Transport respects the module equation -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
local notation "N" => reverseBraided (A := C)
variable {K : Center C ⥤ Center C} [K.Braided] (e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C))
    {Z W U : Center C} {A B : C}
variable {M : Type*} [Category* M] [MonoidalLeftAction C M] {m n p : M}

def through (X Z W : Center C) (f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n) :
    (Z.1 ⊗ X.1) ⊙ₗ m ⟶ (W.1 ⊗ X.1) ⊙ₗ n :=
  (β_ Z X).hom.f ⊵ₗ m ≫ leftActionMap X.1 Z W f ≫ (β_ X W).hom.f ⊵ₗ n

omit [BraidedCategory C] in
@[reassoc] theorem through_natural {X Y : Center C} (r : X ⟶ Y) (Z W : Center C)
    (f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n) :
    (Z.1 ◁ r.f) ⊵ₗ m ≫ through Y Z W f =
      through X Z W f ≫ (W.1 ◁ r.f) ⊵ₗ n := by
  have a := congrArg Center.Hom.f (BraidedCategory.braiding_naturality_right Z r)
  have b := congrArg Center.Hom.f (BraidedCategory.braiding_naturality_left r W)
  simp only [Center.comp_f,Center.whiskerLeft_f,Center.whiskerRight_f] at a b
  unfold through leftActionMap
  simp only [Category.assoc]
  rw [← comp_actionHomLeft_assoc,a,comp_actionHomLeft,← comp_actionHomLeft (β_ X W).hom.f,← b,comp_actionHomLeft]
  simp [whiskerRight_actionHomLeft,action_exchange_assoc,-actionHomLeft_action]

variable [NatTrans.IsMonoidal e.hom]

theorem Moves.through {e : reverseBraided (A := C) ⋙ K ≅ reverseBraided (A := C)}
    [NatTrans.IsMonoidal e.hom] (X : Center C) {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n}
    {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n} (t : Moves e Z W f g) :
    Pair e Z X W X (through X Z W f) (through (K.obj X) (K.obj Z) (K.obj W) g) :=
  (Pair.braid e Z X m).comp ((Pair.left X t).comp (Pair.braid e X W n))

omit [NatTrans.IsMonoidal e.hom] in
theorem shift_form (Z : Center C) (A : C) (m : M) :
    Moves e (Z ⊗ (N).obj A) Z (αₗ Z.1 A m).hom
      ((δ K Z ((N).obj A)).f ⊵ₗ m ≫ ((K.obj Z).1 ◁ (e.hom.app A).f) ⊵ₗ m ≫
        (αₗ (K.obj Z).1 A m).hom) := by
  erw [whiskerLeft_actionHomLeft,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact Moves.shift e Z A m

/-- Moving a compatible family preserves the equation which expresses
C-linearity against positive induction. -/
theorem transfer_linearity [RigidCategory C]
    (h : ModuleInternalHom C m (A ⊙ₗ n) B)
    {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n} {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n}
    {a : Z.1 ⊙ₗ A ⊙ₗ m ⟶ W.1 ⊙ₗ A ⊙ₗ n}
    {b : (K.obj Z).1 ⊙ₗ A ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ A ⊙ₗ n}
    (t : Moves e Z W f g) (s : Moves e Z W a b)
    (l : (αₗ Z.1 A m).hom ≫ a = through ((N).obj A) Z W f ≫ (αₗ W.1 A n).hom) :
    (αₗ (K.obj Z).1 A m).hom ≫ b =
      through ((N).obj A) (K.obj Z) (K.obj W) g ≫ (αₗ (K.obj W).1 A n).hom := by
  have u := (shift_form e Z A m).comp s
  rw [l] at u
  have w := Moves.comp (t.through ((N).obj A)) (shift_form e W A n)
  have v := Moves.unique h u w
  simp only [Category.assoc] at v
  rw [← comp_actionHomLeft_assoc (μ K W ((N).obj A)).f,← Center.comp_f,Functor.Monoidal.μ_δ,
    Center.id_f,id_actionHomLeft,Category.id_comp,← through_natural_assoc] at v
  let : IsIso (e.hom.app A).f := (Center.forget C).map_isIso _
  let : IsIso (δ K Z ((N).obj A)).f := (Center.forget C).map_isIso _
  exact (cancel_epi (((K.obj Z).1 ◁ (e.hom.app A).f) ⊵ₗ m)).mp
    ((cancel_epi ((δ K Z ((N).obj A)).f ⊵ₗ m)).mp v)
end CatLib.SectionTransport
