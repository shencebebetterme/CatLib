/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:43:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.Stabilizer
public import CatLib.TensorCategory.Module.FunctorCokernel
public import CatLib.TensorCategory.Module.OrbitHom
public import Mathlib.RepresentationTheory.FDRep

/-! # The tensor comparison for stabilizer representations -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor.Stabilizer
open CategoryTheory MonoidalCategory MonoidalLeftAction Category
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped Classical MonoidalLeftAction
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LocallyFinite k M] [∀ Y : C, (actionLeft M Y).Additive] [∀ Y : C, (actionLeft M Y).Linear k]
    {H : Type*} [Group H] {X : M} (s : Stabilizer (C := C) H X)
local notation "R" => RightExactModuleFunctor C M M k

/-- The ordinary action on a multiplicity space. -/
def representation (F : ModuleFunctor C M M) : Representation k H (X ⟶ F.toFunctor.obj X) where
  toFun a := (Linear.leftComp k _ (s.e a).inv).comp
    ((Linear.rightComp k _ (s.image F a).hom).comp ((actionLeft M (s.L a)).mapLinearMap k))
  map_one' := LinearMap.ext (s.move_one F)
  map_mul' a b := LinearMap.ext (s.move_mul F a b)

/-- Evaluate and take multiplicities with the stabilizer action. -/
def functor : R ⥤ FDRep k H where
  obj F := FDRep.of (s.representation k F.obj)
  map {F _G} u := ⟨FGModuleCat.ofHom (Linear.rightComp k X (u.hom.hom.app X)), fun a =>
    FGModuleCat.hom_ext (LinearMap.ext fun f => (s.move_map F.obj u.hom a f).symm)⟩
  map_id _ := Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun f => comp_id f))
  map_comp u v := Action.hom_ext _ _ (FGModuleCat.hom_ext
    (LinearMap.ext fun f => (assoc f (u.hom.hom.app X) (v.hom.hom.app X)).symm))

instance : (s.functor k).Additive where
  map_add := by
    intro F G u v
    exact Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun f =>
      Preadditive.comp_add _ _ _ f (u.hom.hom.app X) (v.hom.hom.app X)))

instance : (s.functor k).Linear k where
  map_smul := by
    intro F G u r
    exact Action.hom_ext _ _ (FGModuleCat.hom_ext (LinearMap.ext fun f =>
      Linear.comp_smul _ _ _ f r (u.hom.hom.app X)))

def productMap (F G : R) :
    ((X ⟶ F.obj.toFunctor.obj X) ⊗[k] (X ⟶ G.obj.toFunctor.obj X)) →ₗ[k]
      (X ⟶ G.obj.toFunctor.obj (F.obj.toFunctor.obj X)) := by
  let : G.obj.toFunctor.Linear k := G.property.2
  let : G.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor M M _ G.property.1
  exact TensorProduct.lift {
    toFun f := Linear.rightComp k _ (G.obj.toFunctor.map f)
    map_add' := by
      intro f g
      apply LinearMap.ext
      intro h
      change h ≫ G.obj.toFunctor.map (f+g) = _ + _
      rw [Functor.map_add,Preadditive.comp_add]
      rfl
    map_smul' := by
      intro r f
      apply LinearMap.ext
      intro h
      change h ≫ G.obj.toFunctor.map (r • f) = r • _
      rw [Functor.map_smul,Linear.comp_smul]
      rfl }

def product (F G : R) : (s.functor k).obj F ⊗ (s.functor k).obj G ⟶
    (s.functor k).obj (F ⊗ G) where
  hom := FGModuleCat.ofHom (productMap k F G)
  comm a := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f g
    exact (s.move_comp F.obj G.obj a f g).symm

def unit : 𝟙_ (FDRep k H) ⟶ (s.functor k).obj (𝟙_ R) where
  hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ (𝟙 X))
  comm a := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change r • 𝟙 X = s.representation k (ModuleFunctor.id C M) a (r • 𝟙 X)
    rw [map_smul]
    change _ = r • ((s.e a).inv ≫ s.L a ⊴ₗ 𝟙 X ≫ 𝟙 _ ≫ (s.e a).hom)
    simp


instance lax : (s.functor k).LaxMonoidal where
  ε := s.unit k
  μ := s.product k
  μ_natural_left := by
    intro F F' u G
    apply Action.hom_ext
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f g
    change g ≫ G.obj.toFunctor.map (f ≫ u.hom.hom.app X) =
      (g ≫ G.obj.toFunctor.map f) ≫ G.obj.toFunctor.map (u.hom.hom.app X)
    rw [Functor.map_comp,assoc]
  μ_natural_right := by
    intro G G' F u
    apply Action.hom_ext
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f g
    change (g ≫ u.hom.hom.app X) ≫ G'.obj.toFunctor.map f =
      (g ≫ G.obj.toFunctor.map f) ≫ u.hom.hom.app _
    rw [assoc,assoc,u.hom.hom.naturality]
  associativity := by
    intro F G J
    apply Action.hom_ext
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro f g h
    change (h ≫ J.obj.toFunctor.map (g ≫ G.obj.toFunctor.map f)) ≫ 𝟙 _ =
      (h ≫ J.obj.toFunctor.map g) ≫ J.obj.toFunctor.map (G.obj.toFunctor.map f)
    rw [comp_id,Functor.map_comp,assoc]
  left_unitality := by
    intro F
    apply Action.hom_ext
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro r f
    let : F.obj.toFunctor.Linear k := F.property.2
    change r • f = (f ≫ F.obj.toFunctor.map (r • 𝟙 X)) ≫ 𝟙 _
    rw [comp_id,Functor.map_smul,F.obj.toFunctor.map_id,Linear.comp_smul,comp_id]
  right_unitality := by
    intro F
    apply Action.hom_ext
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'
    intro f r
    change r • f = ((r • 𝟙 X) ≫ f) ≫ 𝟙 _
    rw [comp_id,Linear.smul_comp,id_comp]

end CatLib.ModuleFunctor.Stabilizer
