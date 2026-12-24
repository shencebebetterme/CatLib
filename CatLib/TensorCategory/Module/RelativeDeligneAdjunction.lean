/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:40:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneWhiskering
public import CatLib.TensorCategory.Module.CompositionAdjunction
public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints

/-! # Adjunctions on balanced tensor products

Take the exterior products of the units and counits. The triangles can be
tested on pure tensors, where they follow from the component triangles.
This proves Douglas, Schommer-Pries and Snyder, Theorem 3.3 (4).
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open ModuleAdjunction RightExactModuleFunctor
open scoped CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
universe v u
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M N M' N' P Q : Type u}
    [Category.{v} M] [Category.{v} N] [Category.{v} P]
    [Category.{v} M'] [Category.{v} N'] [Category.{v} Q]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [Abelian M'] [Abelian N'] [Abelian Q] [Linear k M'] [Linear k N'] [Linear k Q]
    [MonoidalRightAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction C M'] [MonoidalLeftAction C N']
    (T : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k)
    (S : RelativeDeligneTensorProduct.{v,u} (C := C) (M := M') (N := N') (P := Q) k)
    {F : Pair k C M N M' N'} {G : Pair k C M' N' M N}
    (d : AdjunctionData F.1 G.1) (e : AdjunctionData F.2 G.2)

omit [Abelian P] [Abelian Q] in
private theorem leftTriangleAt {U : P ⥤ Q} {V : Q ⥤ P}
    {i : 𝟭 P ⟶ U ⋙ V} {j : V ⋙ U ⟶ 𝟭 Q}
    {X X' : P} {Y Y' : Q} (a : U.obj X ≅ Y) (b : V.obj Y ≅ X') (c : U.obj X' ≅ Y')
    {r : X ⟶ X'} {s : Y ⟶ Y'} {t : Y' ⟶ Y}
    (hi : i.app X ≫ V.map a.hom ≫ b.hom = r)
    (hj : j.app Y = U.map b.hom ≫ c.hom ≫ t)
    (hn : U.map r ≫ c.hom = a.hom ≫ s) (h : s ≫ t = 𝟙 _) :
    U.map (i.app X) ≫ j.app (U.obj X) = 𝟙 _ := by
  have nat := j.naturality a.hom
  rw [Functor.id_map, Functor.comp_map] at nat
  apply (cancel_mono a.hom).mp
  rw [Category.assoc, ← nat, hj, ← U.map_comp_assoc (V.map _), ← U.map_comp_assoc, hi,
    reassoc_of% hn, h, Category.comp_id, Category.id_comp]

omit [Abelian P] [Abelian Q] in
private theorem rightTriangleAt {U : P ⥤ Q} {V : Q ⥤ P}
    {i : 𝟭 P ⟶ U ⋙ V} {j : V ⋙ U ⟶ 𝟭 Q}
    {X X' : P} {Y Y' : Q} (a : U.obj X ≅ Y') (b : V.obj Y ≅ X) (c : V.obj Y' ≅ X')
    {r : X ⟶ X'} {s : X' ⟶ X} {t : Y' ⟶ Y}
    (hi : i.app X ≫ V.map a.hom ≫ c.hom = r)
    (hj : j.app Y = U.map b.hom ≫ a.hom ≫ t)
    (hn : V.map t ≫ b.hom = c.hom ≫ s) (h : r ≫ s = 𝟙 _) :
    i.app (V.obj Y) ≫ V.map (j.app Y) = 𝟙 _ := by
  have nat := i.naturality b.hom
  rw [Functor.id_map, Functor.comp_map] at nat
  apply (cancel_mono b.hom).mp
  rw [hj, V.map_comp, V.map_comp, ← Category.assoc, ← nat, Category.assoc, Category.assoc,
    Category.assoc, hn, ← Category.assoc (V.map _), ← Category.assoc (i.app _), hi,
    h]
  exact (Category.comp_id b.hom).trans (Category.id_comp b.hom).symm

local notation "L" => (T.pairProduct S).obj F
local notation "R" => (S.pairProduct T).obj G
local notation "a" m:max n:max => T.pairIso S F m n
local notation "b" p:max q:max => S.pairIso T G p q
local notation "x" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)
local notation "y" p:max q:max => S.tensor.obj.toFunctor.obj (p,q)
local notation "f₁" => F.1.obj.toFunctor
local notation "f₂" => F.2.obj.toFunctor
local notation "g₁" => G.1.obj.toFunctor
local notation "g₂" => G.2.obj.toFunctor

def pairUnit : pairId k C M N ⟶ pairComp F G :=
  ObjectProperty.homMk (moduleUnit d.adj d.mate) ×ₘ
    ObjectProperty.homMk (moduleUnit e.adj e.mate)

def pairCounit : pairComp G F ⟶ pairId k C M' N' :=
  ObjectProperty.homMk (moduleCounit d.adj d.mate) ×ₘ
    ObjectProperty.homMk (moduleCounit e.adj e.mate)

def productUnit : 𝟭 P ⟶ L ⋙ R :=
  T.mapIdentity.inv ≫ (T.pairProduct T).map (pairUnit d e) ≫ (T.pairTensor S T F G).inv

def productCounit : R ⋙ L ⟶ 𝟭 Q :=
  (S.pairTensor T S G F).hom ≫ (S.pairProduct S).map (pairCounit d e) ≫ S.mapIdentity.hom

theorem productUnit_app (m : M) (n : N) :
    (productUnit T S d e).app (x m n) ≫ (R).map (a m n).hom ≫
      (b ((f₁).obj m) ((f₂).obj n)).hom =
    T.tensor.obj.toFunctor.map (d.adj.unit.app m ×ₘ e.adj.unit.app n) := by
  rw [← pairTensor_app, productUnit, NatTrans.comp_app, NatTrans.comp_app,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, pairMap_app]
  erw [← T.mapIdentity_app, Iso.inv_hom_id_app_assoc]
  rfl

theorem productCounit_app (p : M') (q : N') :
    (productCounit T S d e).app (y p q) =
    (L).map (b p q).hom ≫ (a ((g₁).obj p) ((g₂).obj q)).hom ≫
      S.tensor.obj.toFunctor.map (d.adj.counit.app p ×ₘ e.adj.counit.app q) := by
  rw [productCounit, NatTrans.comp_app, NatTrans.comp_app, mapIdentity_app]
  erw [pairMap_app, pairTensor_app_assoc]
  rfl

local notation "η" => productUnit T S d e
local notation "ε" => productCounit T S d e

/-- Adjunctions of right exact module functors induce an adjunction of
the corresponding functors between balanced tensor products. -/
def pairAdjunction : L ⊣ R := Adjunction.mkOfUnitCounit {
  unit := η
  counit := ε
  left_triangle := by
    apply T.ext_of_rightExact (T.pairProduct_exact S F) (T.pairProduct_exact S F)
    intro m n
    change (L).map ((η).app (x m n)) ≫ 𝟙 _ ≫ (ε).app ((L).obj (x m n)) = 𝟙 _
    rw [Category.id_comp]
    refine leftTriangleAt (i := η) (j := ε) (a m n)
      (b ((f₁).obj m) ((f₂).obj n)) (T.pairIso S F _ _)
      (productUnit_app T S d e m n) (productCounit_app T S d e _ _)
      (T.pairIso_natural S F (d.adj.unit.app m) (e.adj.unit.app n)) ?_
    rw [← S.tensor.obj.toFunctor.map_comp, ← S.tensor.obj.toFunctor.map_id]
    exact congrArg S.tensor.obj.toFunctor.map (CategoryTheory.Prod.hom_ext
      (d.adj.left_triangle_components m) (e.adj.left_triangle_components n))
  right_triangle := by
    apply S.ext_of_rightExact (S.pairProduct_exact T G) (S.pairProduct_exact T G)
    intro p q
    change (η).app ((R).obj (y p q)) ≫ 𝟙 _ ≫ (R).map ((ε).app (y p q)) = 𝟙 _
    rw [Category.id_comp]
    refine rightTriangleAt (i := η) (j := ε) (a ((g₁).obj p) ((g₂).obj q))
      (b p q) (S.pairIso T G _ _) (productUnit_app T S d e _ _)
      (productCounit_app T S d e p q)
      (S.pairIso_natural T G (d.adj.counit.app p) (e.adj.counit.app q)) ?_
    rw [← T.tensor.obj.toFunctor.map_comp, ← T.tensor.obj.toFunctor.map_id]
    exact congrArg T.tensor.obj.toFunctor.map (CategoryTheory.Prod.hom_ext
      (d.adj.right_triangle_components p) (e.adj.right_triangle_components q))
}

section Exact

/-- Only the functor has to be exact. In particular no projectivity condition
on the action of the tensor category is needed. -/
def leftAdjointOfExact {D : Type*} [Category* D] [MonoidalCategory D] [LeftRigidCategory D]
    [MonoidalLeftAction D N] [MonoidalLeftAction D N']
    [FiniteAbelianCategory k N] [LocallyFinite k N']
    (H : RightExactModuleFunctor D N N' k) (h : PreservesFiniteLimits H.obj.toFunctor) :
    Σ K : RightExactModuleFunctor D N' N k, AdjunctionData K H := by
  let V := H.obj.toFunctor
  letI : V.Linear k := H.property.2
  letI : V.Additive := Functor.additive_of_preserves_binary_products _
  letI : V.IsRightAdjoint := FiniteLeftAdjoint.isRightAdjoint k V
  let j := Adjunction.ofIsRightAdjoint V
  let W := V.leftAdjoint
  letI : W.IsLeftAdjoint := j.isLeftAdjoint
  letI : V.LeftLinear D := H.obj.linear
  letI : W.LeftLinear D := leftAdjointLinear (C := D) j
  exact ⟨⟨{ toFunctor := W, linear := inferInstance },
      inferInstanceAs (PreservesFiniteColimits W), leftAdjoint_kLinear k j⟩,
    j, fun X => (mate_iff j X).mp (unit_colineator j X)⟩

/-- Douglas–Schommer-Pries–Snyder 3.3 (4). Exact module functors induce an
exact functor on balanced products. Right exactness is built into the lift. -/
theorem mapModuleFunctors_exact [RigidCategory C]
    [FiniteAbelianCategory k M] [FiniteAbelianCategory k N]
    [LocallyFinite k M'] [LocallyFinite k N']
    (H : RightExactModuleFunctor Cᴹᵒᵖ M M' k) (K : RightExactModuleFunctor C N N' k)
    (h : PreservesFiniteLimits H.obj.toFunctor) (i : PreservesFiniteLimits K.obj.toFunctor) :
    PreservesFiniteLimits (T.mapModuleFunctors S H K).obj ∧
      PreservesFiniteColimits (T.mapModuleFunctors S H K).obj := by
  obtain ⟨H',j⟩ := leftAdjointOfExact H h
  obtain ⟨K',l⟩ := leftAdjointOfExact K i
  let : (T.mapModuleFunctors S H K).obj.IsRightAdjoint :=
    (S.pairAdjunction T (F := (H', K')) (G := (H, K)) j l).isRightAdjoint
  exact ⟨inferInstance, (T.mapModuleFunctors S H K).property.1⟩

end Exact

end CatLib.RelativeDeligneTensorProduct
