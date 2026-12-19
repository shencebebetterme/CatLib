/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:22:48 +08:00
-/
module

public import CatLib.TensorCategory.Center.TransportMonodromy

/-! # Transport on tensor products of two central objects -/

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
variable {X Y T : Center C}

/-- Absorb the tensorators of K at both ends of an evaluated arrow. -/
def Pair (X Z Y W : Center C)
    (f : (X.1 ⊗ Z.1) ⊙ₗ m ⟶ (Y.1 ⊗ W.1) ⊙ₗ n)
    (g : ((K.obj X).1 ⊗ (K.obj Z).1) ⊙ₗ m ⟶ ((K.obj Y).1 ⊗ (K.obj W).1) ⊙ₗ n) : Prop :=
  Moves e (X ⊗ Z) (Y ⊗ W) f ((δ K X Z).f ⊵ₗ m ≫ g ≫ (μ K Y W).f ⊵ₗ n)

namespace Pair
variable {e}
theorem left (X : Center C) {f : Z.1 ⊙ₗ m ⟶ W.1 ⊙ₗ n}
    {g : (K.obj Z).1 ⊙ₗ m ⟶ (K.obj W).1 ⊙ₗ n} (t : Moves e Z W f g) :
    Pair e X Z X W (leftActionMap X.1 Z W f) (leftActionMap (K.obj X).1 (K.obj Z) (K.obj W) g) := by
  unfold Pair leftActionMap
  simpa only [Category.assoc] using t.left X

variable [NatTrans.IsMonoidal e.hom]

theorem comp {f : (X.1 ⊗ Z.1) ⊙ₗ m ⟶ (Y.1 ⊗ W.1) ⊙ₗ n}
    {g : ((K.obj X).1 ⊗ (K.obj Z).1) ⊙ₗ m ⟶ ((K.obj Y).1 ⊗ (K.obj W).1) ⊙ₗ n}
    {f' : (Y.1 ⊗ W.1) ⊙ₗ n ⟶ (T.1 ⊗ U.1) ⊙ₗ p}
    {g' : ((K.obj Y).1 ⊗ (K.obj W).1) ⊙ₗ n ⟶ ((K.obj T).1 ⊗ (K.obj U).1) ⊙ₗ p}
    (t : Pair e X Z Y W f g) (s : Pair e Y W T U f' g') :
    Pair e X Z T U (f ≫ f') (g ≫ g') := by
  have r := Moves.comp t s
  rw [Category.assoc,Category.assoc,← comp_actionHomLeft_assoc,← Center.comp_f,
    Functor.Monoidal.μ_δ,Center.id_f,id_actionHomLeft,Category.id_comp] at r
  unfold Pair
  rwa [Category.assoc g]

variable (e)
theorem braid (X Y : Center C) (m : M) :
    Pair e X Y Y X ((β_ X Y).hom.f ⊵ₗ m) ((β_ (K.obj X) (K.obj Y)).hom.f ⊵ₗ m) := by
  have t := Moves.map e (β_ X Y).hom m
  rw [K.map_braiding,Center.comp_f,Center.comp_f,comp_actionHomLeft,comp_actionHomLeft] at t
  exact t

theorem braid_inv (X Y : Center C) (m : M) :
    Pair e Y X X Y ((β_ X Y).inv.f ⊵ₗ m) ((β_ (K.obj X) (K.obj Y)).inv.f ⊵ₗ m) := by
  have t := Moves.map e (β_ X Y).inv m
  have q : K.map (β_ X Y).inv =
      δ K Y X ≫ (β_ (K.obj X) (K.obj Y)).inv ≫ μ K X Y := by
    apply (cancel_mono (K.map (β_ X Y).hom)).mp
    rw [← K.map_comp,Iso.inv_hom_id,K.map_id,Category.assoc,Category.assoc,
      Functor.LaxBraided.braided,Iso.inv_hom_id_assoc,Functor.Monoidal.δ_μ]
  rw [q,Center.comp_f,Center.comp_f,comp_actionHomLeft,comp_actionHomLeft] at t
  exact t

end Pair
end CatLib.SectionTransport
