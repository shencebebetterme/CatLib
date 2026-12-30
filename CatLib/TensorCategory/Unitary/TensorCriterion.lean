/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:30:32 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Functor
public import CatLib.TensorCategory.Unitary.Coherence
public import CatLib.TensorCategory.Unitary.CoisometricTensorator

/-! # Detecting unitarity on binary comparison maps

An image of the unit is isomorphic to the unit, so left tensoring by
it is faithful. The right unit diagram therefore detects the adjoint
of the unit comparison. This generalizes the fusion-category criteria of
Ce Shen and quantum-topology (4934c65) to any two unitary monoidal categories.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.Monoidal UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [DaggerCategory C] [DaggerCategory D] [UnitaryMonoidalCategory C] [UnitaryMonoidalCategory D]

/-- The binary comparison maps force the unit comparison to be unitary. -/
theorem TensorCategory.dagger_ε_of_dagger_μ (F : C ⥤ D) [F.Monoidal]
    (h : Unitary.PreservesDagger F) (u : ∀ X Y : C, dagger (μ F X Y) = δ F X Y) :
    dagger (ε F) = η F := by
  let X := 𝟙_ C
  let e : 𝟭 D ≅ tensorLeft (F.obj X) :=
    (leftUnitorNatIso D).symm ≪≫ (tensoringLeft D).mapIso (εIso F)
  let := Functor.Faithful.of_iso e
  apply (tensorLeft (F.obj X)).map_injective
  have p := congrArg dagger (Functor.LaxMonoidal.right_unitality F X)
  rw [rightUnitor_unitary,Functor.OplaxMonoidal.oplax_right_unitality,
    DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,dagger_whiskerLeft,u,
    ← h,rightUnitor_unitary,Category.assoc,cancel_epi,cancel_epi] at p
  exact p.symm

/-- For a dagger functor it suffices to test the binary comparison maps. -/
theorem Unitary.of_tensor (F : C ⥤ D) [F.Monoidal] (h : Unitary.PreservesDagger F)
    (t : ∀ X Y : C, IsCoisometry (μ F X Y)) : Unitary.IsUnitary F := by
  have u (X Y : C) : dagger (μ F X Y) = δ F X Y :=
    IsCoisometry.unitary (e := μIso F X Y) (t X Y)
  exact ⟨h,TensorCategory.dagger_ε_of_dagger_μ F h u,u⟩

end CatLib
