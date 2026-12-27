/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:18:31 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleRelativeTensor
public import CatLib.FusionCategory.Morita.InverseDual

/-!
# Center action on bimodule endofunctors

For an invertible `M : C-D`, an object `Z : Z(C)` acts by the bimodule
endofunctor `m ↦ Z · m`. This is a tensor equivalence to the category
of bimodule endofunctors in functional composition order. Its restriction
to invertible objects identifies bimodule symmetries with `Inv(Z(C))`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§4 and 5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  linearModule

section
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
local notation "P" => M.carrier
local notation "R" => M.rightActionDual
local notation "A" => DualModuleCategory C P k
local notation "B" => BimoduleFunctor C D P P

/-- Recover a bimodule transformation from an intertwiner of relative crossings. -/
def ofRelativeCenterMap {X Y : RelativeCenter R} (f : X ⟶ Y) :
    M.ofRelativeCenter X ⟶ M.ofRelativeCenter Y where
  hom := f.f.unmop.hom.hom
  left := f.f.unmop.hom.comm
  right Z m := by
    have a : (X.2.β Z).inv ≫ f.f ▷ (R).obj Z =
        (R).obj Z ◁ f.f ≫ (Y.2.β Z).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← f.comm, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    exact congrArg (fun t => t.unmop.hom.hom.app m) a

/-- Inverse to the relative center functor, without any choice of
representatives of endofunctors. -/
def fromRelativeCenter : RelativeCenter R ⥤ Bᴹᵒᵖ where
  obj X := mop (M.ofRelativeCenter X)
  map f := (M.ofRelativeCenterMap f).mop

/-- The unit and counit have identity components on the underlying functors. -/
def bimoduleRelativeEquivalence : Bᴹᵒᵖ ≌ RelativeCenter R :=
  CategoryTheory.Equivalence.mk M.bimoduleCenter M.fromRelativeCenter
    (NatIso.ofComponents (fun T => Iso.refl T) (by
      intro X Y f
      change f ≫ 𝟙 Y = 𝟙 X ≫ f
      simp))
    (NatIso.ofComponents (M.relativeCenterIso) (by
      intro X Y f
      apply RelativeCenter.Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      simp))

instance : M.fromRelativeCenter.Monoidal := by
  let e := M.bimoduleRelativeEquivalence
  let : e.functor.Monoidal := show M.bimoduleCenter.Monoidal from inferInstance
  exact e.inverseMonoidal

instance : M.fromRelativeCenter.IsEquivalence :=
  show M.bimoduleRelativeEquivalence.inverse.IsEquivalence from inferInstance


/-- The functor `Z ↦ (m ↦ Z · m)`, including both module lineators. -/
def centralEndofunctor : Center C ⥤ Bᴹᵒᵖ :=
  DualModuleCategory.centerAction C P k ⋙ RelativeCenter.restrict R ⋙ M.fromRelativeCenter

instance : M.centralEndofunctor.Monoidal := by unfold centralEndofunctor; infer_instance

/-- The underlying endofunctor is left translation on the original bimodule. -/
@[simp] theorem centralEndofunctor_obj (Z : Center C) :
    (M.centralEndofunctor.obj Z).unmop.toFunctor = actionLeft P Z.1 := rfl

/-- The map induced by `f : Z ⟶ W` has components `f · id_m`. -/
theorem centralEndofunctor_map {Z W : Center C} (f : Z ⟶ W) (m : P) :
    (M.centralEndofunctor.map f).unmop.hom.app m = f.f ⊵ₗ m := rfl

end

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] (M : FiniteSemisimpleBimoduleCategory k C D)
local notation "P" => M.carrier
/-- If right translations exhaust the dual and the module is nonzero,
all bimodule endofunctors are central translations. -/
theorem centralEndofunctor_isEquivalence [M.rightActionDual.IsEquivalence]
    (s : P) (nz : ¬ IsZero s) : M.centralEndofunctor.IsEquivalence := by
  let := DualModuleCategory.doubleDualIsEquivalence (C := C) k M.semisimple s nz
  let := DualModuleCategory.centerActionIsEquivalenceOfDoubleDual k C P
  unfold centralEndofunctor
  infer_instance

end CatLib.FiniteSemisimpleBimoduleCategory
