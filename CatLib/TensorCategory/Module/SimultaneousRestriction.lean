/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:29:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimultaneousLineator

/-! # Restriction of simultaneous endofunctors

Use the two inclusions into the Deligne product to split the simultaneous
lineator. Both inclusions are compatible with composition and detect the
module condition on exterior pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
attribute [local instance 2000] MonoidalLeftAction.monoidalOppositeLeftAction
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
local notation "R" => RightExactModuleFunctor C M M k
local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "B" => BimoduleFunctor C (RightExactModuleFunctor C M M k) M M

namespace SimultaneousAction
open JointLineator

variable {E : Type*} [Category* E] [MonoidalCategory E]
    {J : C × DualModuleCategory C M k ⥤ E} [J.Monoidal]
    [MonoidalLeftAction E M] (r : SimultaneousAction J)
    {U V : ModuleFunctor E M M}

/-- Restrict the simultaneous action of `C ⊠ C*_M` along the two factors. -/
abbrev split (U : ModuleFunctor E M M) := (r.restrict U).bimodule

omit [LinearModuleCategory C M k] in
theorem comm_iff (f : U.toFunctor ⟶ V.toFunctor) (P : A) (m : M) :
    (μₗ U.toFunctor (J.obj P) m ≫ f.app (J.obj P ⊙ₗ m) =
      J.obj P ⊴ₗ f.app m ≫ μₗ V.toFunctor (J.obj P) m) ↔
    (((r.restrict U).iso P m).hom ≫ f.app (pairObj P m) =
      (pairFunctor P).map (f.app m) ≫ ((r.restrict V).iso P m).hom) := by
  rw [← cancel_mono (V.toFunctor.map (r.iso P m).hom), Category.assoc, ← f.naturality,
    r.restrict_comm_assoc, Category.assoc, r.restrict_comm, reassoc_of% r.natural_obj, cancel_epi]
  rfl

omit [LinearModuleCategory C M k] in
theorem split_comm (f : U ⟶ V) (P : A) (L : M ⥤ M)
    (a : ∀ m, pairObj P m ≅ L.obj m)
    (nat : ∀ {m n} (g : m ⟶ n),
      (pairFunctor P).map g ≫ (a n).hom = (a m).hom ≫ L.map g) (m : M) :
    ((r.restrict U).adapt P L a m).hom ≫ f.hom.app (L.obj m) =
      L.map (f.hom.app m) ≫ ((r.restrict V).adapt P L a m).hom := by
  have eq := (r.comm_iff (U := U) (V := V) f.hom P m).mp (f.comm _ _)
  apply (cancel_epi (a _).hom).mp
  erw [adapt_comm_assoc, f.hom.naturality, reassoc_of% eq, ← reassoc_of% nat, adapt_comm]

/-- A module transformation restricts to a bimodule transformation. -/
def splitMap (f : U ⟶ V) : r.split U ⟶ r.split V where
  hom := f.hom
  left := fun X m => (r.comm_iff (U := U) (V := V) f.hom (X, 𝟙_ D) m).mp (f.comm _ _)
  right := fun Y m => r.split_comm f (rPair Y) (carrier Y) (rIso Y) (r_nat Y) m

omit [LinearModuleCategory C M k] in
/-- Conversely, a bimodule transformation commutes with every pure action. -/
theorem comm_of_split (f : r.split U ⟶ r.split V) (P : A) (m : M) :
    μₗ U.toFunctor (J.obj P) m ≫ f.hom.app (J.obj P ⊙ₗ m) =
      J.obj P ⊴ₗ f.hom.app m ≫ μₗ V.toFunctor (J.obj P) m := by
  rw [r.comm_iff (U := U) (V := V)]
  obtain ⟨X,Y⟩ := P
  have hl : ((r.restrict U).l X m).hom ≫ f.hom.app (X ⊙ₗ m) =
      X ⊴ₗ f.hom.app m ≫ ((r.restrict V).l X m).hom := f.left X m
  have hr : ((r.restrict U).r Y (X ⊙ₗ m)).hom ≫ f.hom.app ((carrier Y).obj (X ⊙ₗ m)) =
      (carrier Y).map (f.hom.app (X ⊙ₗ m)) ≫ ((r.restrict V).r Y (X ⊙ₗ m)).hom := f.right Y _
  erw [(r.restrict U).right_left X Y, (r.restrict V).right_left X Y, Category.assoc, hr, ← (carrier Y).map_comp_assoc, hl,
    (carrier Y).map_comp, Category.assoc]
  rfl

/-- Restriction acts as the identity on the underlying transformations. -/
def splitFunctor : ModuleFunctor E M M ⥤ B where
  obj := r.split
  map := r.splitMap
  map_id _ := rfl
  map_comp _ _ := rfl

instance : r.splitFunctor.Faithful where
  map_injective h := ModuleFunctor.Hom.ext (congrArg BimoduleFunctor.Hom.hom h)

omit [LinearModuleCategory C M k] in
theorem split_id (P : A) {L : M ⥤ M} (a : ∀ m, pairObj P m ≅ L.obj m) (m : M) :
    ((r.restrict (ModuleFunctor.id E M)).adapt P L a m).hom = 𝟙 (L.obj m) := by
  change (a m).inv ≫ ((r.iso P m).inv ≫ 𝟙 _ ≫ (r.iso P m).hom) ≫ (a m).hom = _
  simp

omit [LinearModuleCategory C M k] in
theorem split_comp (U V : ModuleFunctor E M M) (P : A) {L : M ⥤ M}
    (a : ∀ m, pairObj P m ≅ L.obj m) (m : M) :
    ((r.restrict (U.comp V)).adapt P L a m).hom =
      ((r.restrict V).adapt P L a (U.toFunctor.obj m)).hom ≫
        V.toFunctor.map ((r.restrict U).adapt P L a m).hom := by
  simp only [adapt, restrict, μₗIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (a _).inv ≫ ((r.iso P _).inv ≫
    (μₗ V.toFunctor _ _ ≫ V.toFunctor.map (μₗ U.toFunctor _ _)) ≫
    V.toFunctor.map (U.toFunctor.map (r.iso P _).hom)) ≫
    V.toFunctor.map (U.toFunctor.map (a _).hom) = _
  simp

/-- The identity functor carries the identity lineators after restriction. -/
def splitUnit : 𝟙_ B ≅ r.splitFunctor.obj (𝟙_ (ModuleFunctor E M M)) := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    let P : A := (X, 𝟙_ D)
    change 𝟙 (X ⊙ₗ m) ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ (r.iso P m).inv ≫ 𝟙 _ ≫ (r.iso P m).hom
    simp
  · intro Y m
    change 𝟙 _ ≫ 𝟙 _ = (carrier Y).map (𝟙 m) ≫ ((r.restrict (ModuleFunctor.id E M)).r Y m).hom
    simp [JointLineator.r, r.split_id]

/-- Both lineators on the composite agree with the composite lineators. -/
def splitTensor (U V : ModuleFunctor E M M) :
    r.splitFunctor.obj U ⊗ r.splitFunctor.obj V ≅ r.splitFunctor.obj (U ⊗ V) := by
  refine BimoduleFunctor.isoMk (Iso.refl _) ?_ ?_
  · intro X m
    change (((r.restrict V).l X (U.toFunctor.obj m)).hom ≫
      V.toFunctor.map ((r.restrict U).l X m).hom) ≫ 𝟙 _ =
      X ⊴ₗ 𝟙 _ ≫ ((r.restrict (U.comp V)).l X m).hom
    rw [Category.comp_id, actionHomRight_id, Category.id_comp]
    let P : A := (X, 𝟙_ D)
    change ((r.iso P _).inv ≫ μₗ V.toFunctor _ _ ≫ V.toFunctor.map (r.iso P _).hom) ≫
      V.toFunctor.map ((r.iso P _).inv ≫ μₗ U.toFunctor _ _ ≫ U.toFunctor.map (r.iso P m).hom) =
      (r.iso P _).inv ≫ (μₗ V.toFunctor _ _ ≫ V.toFunctor.map (μₗ U.toFunctor _ _)) ≫
      V.toFunctor.map (U.toFunctor.map (r.iso P m).hom)
    simp
  · intro Y m
    change (((r.restrict V).r Y (U.toFunctor.obj m)).hom ≫
      V.toFunctor.map ((r.restrict U).r Y m).hom) ≫ 𝟙 _ =
      (carrier Y).map (𝟙 _) ≫ ((r.restrict (U.comp V)).r Y m).hom
    rw [Category.comp_id, (carrier Y).map_id, Category.id_comp]
    exact (r.split_comp U V (rPair Y) (L := carrier Y) (rIso Y) m).symm

instance : r.splitFunctor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := r.splitUnit
  μIso := r.splitTensor
  μIso_hom_natural_left := by
    intro U V f W
    apply BimoduleFunctor.Hom.ext
    ext m
    change W.toFunctor.map (f.hom.app m) ≫ 𝟙 _ = 𝟙 _ ≫ W.toFunctor.map (f.hom.app m)
    simp
  μIso_hom_natural_right := by
    intro V W U f
    apply BimoduleFunctor.Hom.ext
    ext m
    change f.hom.app (U.toFunctor.obj m) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.app (U.toFunctor.obj m)
    simp
  associativity := by
    intro U V W
    apply BimoduleFunctor.Hom.ext
    ext m
    change W.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := by
    intro U
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 _ = U.toFunctor.map (𝟙 m) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality := by
    intro U
    apply BimoduleFunctor.Hom.ext
    ext m
    change 𝟙 (U.toFunctor.obj m) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp }

end SimultaneousAction
end CatLib.DualModuleCategory
