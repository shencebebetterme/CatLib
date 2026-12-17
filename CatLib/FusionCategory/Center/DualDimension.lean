/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:08:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Center.DominantMorita

/-! # Intrinsic dimension of the dual of an indecomposable module category (EGNO 9.3.9) -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
local notation "D" => DualModuleCategory C M k

/-- A linear tensor equivalence between the centers identifies intrinsic global dimensions. -/
theorem FusionCenter.categoricalDim_eq_of_centerEquivalence
    {B : Type*} [Category* B] [FusionCategory k B]
    (e : Center C ≌ Center B) [e.functor.Monoidal] [e.functor.Linear k]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass B, i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = categoricalDimOfIso k t := by
  let := SimpleClass.fintype k (Center C)
  let := SimpleClass.fintype k (Center B)
  let a := simpleDoubleDualIso (C := Center C) k
  let b := simpleDoubleDualIso (C := Center B) k
  have centers := categoricalDimOfIso_equivalence (C := Center C) («D» := Center B) k a b e
  have src := center_dimension_square (k := k) (C := C) s a
  have dst := center_dimension_square (k := k) (C := B) t b
  exact categoricalDimOfIso_eq_of_sq_eq (C := C) («D» := B) k s t (src.symm.trans (centers.trans dst))

include ss irr in
/-- EGNO 9.3.9 for the actual dual category with tensor product given by composition
of module endofunctors. The equivalence on centers may reverse the braiding. -/
theorem DualModuleCategory.globalCategoricalDim :
    letI := DualModuleCategory.fusion (C := C) k ss irr
    letI := (DualModuleCategory.fusion (C := C) k ss irr).rigid
    ∀ (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual _).obj i.rep)
      (t : ∀ i : SimpleClass D, i.rep ≅ (doubleDual _).obj i.rep),
      categoricalDimOfIso k s = categoricalDimOfIso k t := by
  let := DualModuleCategory.fusion (C := C) k ss irr
  let := (DualModuleCategory.fusion (C := C) k ss irr).rigid
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let s : SimpleClass M := Classical.choice inferInstance
  let : (doubleDualAction k C M).IsEquivalence := doubleDualIsEquivalence k ss s.rep (Simple.not_isZero _)
  let e := centerEquivalence k C M
  let := reverseBraiding (Center D)
  exact categoricalDim_eq_of_centerEquivalence (C := C) (B := D) k e.equiv

end CatLib
