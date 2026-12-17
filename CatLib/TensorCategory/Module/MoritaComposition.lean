/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:04:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaCokernel

/-! # Composition in the Morita construction (EGNO 7.12.16)

Postcomposition with two successive module functors is canonically
isomorphic to postcomposition with their composite. This associator is
equivariant for the precomposition action. On endofunctors it gives
the tensor comparison, in diagrammatic composition order.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RightExactModuleFunctor.abelian

universe u v w z t s
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]
    {T : Type s} [Category.{v} T] [Abelian T] [Linear k T] [MonoidalLeftAction C T]
    [LinearModuleCategory C T k] [FiniteAbelianCategory k T]
    (exactN : IsExactModuleAction C N) (exactP : IsExactModuleAction C P)
    (exactT : IsExactModuleAction C T)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k

/-- The composition constraint of (7.36) at two successive module functors. -/
def moritaHomCompIso (F : RightExactModuleFunctor C N P k)
    (G : RightExactModuleFunctor C P T k) :
    (postcompose X ((moritaHom k M exactP exactT).obj G)).obj
        ((moritaHom k M exactN exactP).obj F) ≅
      (moritaHom k M exactN exactT).obj ((postcompose N G).obj F) := by
  let e : postcompose M F ⋙ postcompose M G ≅ postcompose M ((postcompose N G).obj F) :=
    NatIso.ofComponents (fun H => ObjectProperty.isoMk _
      (ModuleFunctor.compAssoc H.obj F.obj G.obj)) (by
        intro H I f
        apply ObjectProperty.hom_ext
        apply ModuleFunctor.Hom.ext
        ext m
        change G.obj.toFunctor.map (F.obj.toFunctor.map (f.hom.hom.app m)) ≫ 𝟙 _ =
          𝟙 _ ≫ G.obj.toFunctor.map (F.obj.toFunctor.map (f.hom.hom.app m))
        simp)
  let U := (postcompose X ((moritaHom k M exactP exactT).obj G)).obj
    ((moritaHom k M exactN exactP).obj F)
  let V := (moritaHom k M exactN exactT).obj ((postcompose N G).obj F)
  let e' : U.obj.toFunctor ≅ V.obj.toFunctor := e
  have equiv : IsModuleNatTrans D e'.hom := by
    intro A H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ G.obj.toFunctor.map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := U.obj) (G := V.obj) e' equiv (equiv.inv e'))

local notation "L" => moritaHom k M exactN exactN

/-- The endofunctor comparison is strong monoidal in diagrammatic order. -/
instance moritaHom_monoidal : (L).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (moritaHomUnitIso k M exactN).symm
  μIso := moritaHomCompIso k M exactN exactN exactN
  μIso_hom_natural_left := by
    intro F G f H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext I
    apply ModuleFunctor.Hom.ext
    ext m
    change H.obj.toFunctor.map (f.hom.hom.app _) ≫ 𝟙 _ =
      𝟙 _ ≫ H.obj.toFunctor.map (f.hom.hom.app _)
    simp
  μIso_hom_natural_right := by
    intro F G H f
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext I
    apply ModuleFunctor.Hom.ext
    ext m
    change f.hom.hom.app _ ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom.app _
    simp
  associativity := by
    intro F G H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext I
    apply ModuleFunctor.Hom.ext
    ext m
    change H.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality := by
    intro F
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext I
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ = F.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  right_unitality := by
    intro F
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext I
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp }

end CatLib.DualModuleCategory
