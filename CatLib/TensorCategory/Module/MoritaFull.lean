/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:02:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaOrbit

/-! # Full faithfulness in categorical Morita duality (EGNO 7.12.16)

For a faithful module functor `A : N ⥤ M` and a left adjoint `B`, the
counit presents every functor out of `N` as a quotient of one factoring
through `M`. A transformation of equivariant postcomposition functors
descends along this quotient, and is determined by its component at `B`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Action
variable {k : Type*} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    {P : Type*} [Category* P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

set_option maxHeartbeats 600000 in
/-- Naturality at the counit and equivariance at `H ⋙ A` give the descent square. -/
private theorem descent_square {A : RightExactModuleFunctor C N M k} {B : X}
    (d : AdjunctionData B A) {F G : RightExactModuleFunctor C N P k}
    (a : equivariantPostcompose M F ⟶ equivariantPostcompose M G) (H : X) :
    (precompose P H).map ((precompose P A).map (a.hom.app B) ≫
        (d.precomposeAdjunction P).counit.app G) =
      (precompose P H).map ((d.precomposeAdjunction P).counit.app F) ≫ a.hom.app H := by
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  let L : D := mop (mop ((postcompose M A).obj H))
  have he := congrArg (fun t => t.hom.hom.app m) (a.comm L B)
  change 𝟙 _ ≫ (a.hom.app ((postcompose M B).obj ((postcompose M A).obj H))).hom.hom.app m =
    (a.hom.app B).hom.hom.app (A.obj.toFunctor.obj (H.obj.toFunctor.obj m)) ≫ 𝟙 _ at he
  rw [Category.id_comp, Category.comp_id] at he
  have w := congrArg (fun t => t.hom.hom.app m)
    (a.hom.naturality ((d.postcomposeAdjunction M).counit.app H))
  let p := d.adj.counit.app (H.obj.toFunctor.obj m)
  change F.obj.toFunctor.map (𝟙 _ ≫ p ≫ 𝟙 _) ≫ (a.hom.app H).hom.hom.app m =
    (a.hom.app ((postcompose M B).obj ((postcompose M A).obj H))).hom.hom.app m ≫
      G.obj.toFunctor.map (𝟙 _ ≫ p ≫ 𝟙 _) at w
  change (a.hom.app B).hom.hom.app (A.obj.toFunctor.obj (H.obj.toFunctor.obj m)) ≫
      (𝟙 _ ≫ G.obj.toFunctor.map p ≫ 𝟙 _) =
    (𝟙 _ ≫ F.obj.toFunctor.map p ≫ 𝟙 _) ≫ (a.hom.app H).hom.hom.app m
  simpa only [Category.comp_id, Category.id_comp, he] using w.symm

end Action

universe u v w z t
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {P : Type t} [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "X" => RightExactModuleFunctor C M N k
local notation "Y" => RightExactModuleFunctor C M P k

set_option maxHeartbeats 1000000 in
/-- EGNO 7.12.16, full faithfulness on Hom categories. -/
def moritaHomFullyFaithful (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (exactP : IsExactModuleAction C P) (faithful : IsFaithfulModuleCategory C M) :
    (moritaHom k M exactN exactP).FullyFaithful := by
  let ⟨A, hA⟩ := Classical.indefiniteDescription _ (exists_faithful_module_functor k N faithful)
  let ⟨B, d⟩ := leftAdjointData A exactN
  let := precompose_faithful_of_adjunction d P
  let K := moritaHom k M exactN exactP
  letI : K.Faithful := ⟨fun h => (precompose P B).map_injective
    (congrArg (fun t => t.hom.hom.app B) h)⟩
  letI : K.Full := by
    constructor
    intro F G a
    let := RightExactModuleFunctor.abelian k C N P
    let p := (d.precomposeAdjunction P).counit.app F
    let g := (precompose P A).map (a.hom.hom.app B) ≫ (d.precomposeAdjunction P).counit.app G
    let : Epi p := precompose_cover d P F
    have sq (H : X) : (precompose P H).map g = (precompose P H).map p ≫ a.hom.hom.app H :=
      descent_square d (F := F) (G := G) a.hom H
    have vanish : kernel.ι p ≫ g = 0 := by
      apply (precompose P B).map_injective
      rw [Functor.map_comp, sq, ← Category.assoc, ← Functor.map_comp, kernel.condition,
        Functor.map_zero, zero_comp, Functor.map_zero]
    refine ⟨Abelian.epiDesc p g vanish, ?_⟩
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    let := (precompose_exact P H exactM exactN).2
    apply (cancel_epi ((precompose P H).map p)).mp
    change (precompose P H).map p ≫ (precompose P H).map (Abelian.epiDesc p g vanish) = _
    rw [← Functor.map_comp, Abelian.comp_epiDesc, sq]
  exact Functor.FullyFaithful.ofFullyFaithful K

end CatLib.DualModuleCategory
