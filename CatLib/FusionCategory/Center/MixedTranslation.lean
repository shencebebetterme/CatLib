/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:04:17 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaEquivalence
public import CatLib.TensorCategory.Module.DualCenterBraiding
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # Central translations under change of module category

On the category of module functors from M to N a central object can be
applied either at the target or at the source. Each functor's lineator
identifies these two operations, equivariantly for precomposition.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

section Crossing
variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [MonoidalLeftAction C M] [Category* N] [MonoidalLeftAction C N]

/-- A central translation crosses a module functor between distinct categories. -/
def ModuleFunctor.translationCrossing (Z : Center C) (P : ModuleFunctor C M N) :
    P.comp (ModuleFunctor.centralTranslation Z) ≅ (ModuleFunctor.centralTranslation Z).comp P := by
  let e : (P.comp (ModuleFunctor.centralTranslation Z)).toFunctor ≅
      ((ModuleFunctor.centralTranslation Z).comp P).toFunctor :=
    NatIso.ofComponents (fun m => μₗIso P.toFunctor Z.1 m)
      (fun f => μₗ_naturality_right P.toFunctor Z.1 f)
  have h : IsModuleNatTrans C e.hom := by
    intro X m
    change ((centralActionIso Z X (P.toFunctor.obj m)).inv ≫ Z.1 ⊴ₗ μₗ P.toFunctor X m) ≫
        μₗ P.toFunctor Z.1 (X ⊙ₗ m) =
      X ⊴ₗ μₗ P.toFunctor Z.1 m ≫ μₗ P.toFunctor X (Z.1 ⊙ₗ m) ≫ P.toFunctor.map (centralActionIso Z X m).inv
    apply (cancel_epi (centralActionIso Z X (P.toFunctor.obj m)).hom).mp
    apply (cancel_mono (P.toFunctor.map (centralActionIso Z X m).hom)).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_map, Category.comp_id] using
      (centralActionIso_lineator Z X P.toFunctor m).symm
  exact ModuleFunctor.isoMk e h (IsModuleNatTrans.inv (C := C) e h)

end Crossing

namespace DualModuleCategory
section Translation
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (M : Type*) [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    (N : Type*) [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ X : C, (actionLeft N X).Linear k] [∀ X : C, PreservesFiniteColimits (actionLeft N X)]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N k
local notation "J" => centerAction C M k ⋙ CenterOpposite.functor (DualModuleCategory C M k)

/-- Morita postcomposition carries the central translation on N to the
central translation for the reverse dual acting by precomposition. -/
def postTranslationIso (Z : Center C) :
    equivariantPostcompose M (centralActionObj (M := N) k Z).unmop ≅
      ModuleFunctor.centralTranslation (M := K) ((J).obj Z) := by
  let e : (equivariantPostcompose M (centralActionObj (M := N) k Z).unmop).toFunctor ≅
      (ModuleFunctor.centralTranslation (M := K) ((J).obj Z)).toFunctor :=
    NatIso.ofComponents (fun F => ObjectProperty.isoMk _ (ModuleFunctor.translationCrossing Z F.obj)) (by
      intro F G f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact (f.hom.comm Z.1 m).symm)
  have h : IsModuleNatTrans D e.hom := by
    intro A F
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change 𝟙 _ ≫ (μₗ F.obj.toFunctor Z.1 _ ≫ F.obj.toFunctor.map (μₗ A.unmop.unmop.obj.toFunctor Z.1 m)) =
      μₗ F.obj.toFunctor Z.1 _ ≫ (𝟙 _ ≫ F.obj.toFunctor.map (μₗ A.unmop.unmop.obj.toFunctor Z.1 m)) ≫ 𝟙 _
    simp
  exact ModuleFunctor.isoMk e h (IsModuleNatTrans.inv (C := D) e h)

end Translation

universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N k
local notation "J" => centerAction C M k ⋙ CenterOpposite.functor (DualModuleCategory C M k)
local instance mixedTranslateM (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance mixedTranslateN (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2

/-- The vacuum multiplicity space for N is identified linearly with
that for the module functor category over the reverse dual. -/
def moritaVacuumEquiv (exactM : IsExactModuleAction C M) (exactN : IsExactModuleAction C N)
    (faithful : IsFaithfulModuleCategory C M)
    [∀ A : D, PreservesFiniteColimits (actionLeft K A)] [∀ A : D, (actionLeft K A).Linear k]
    (Z : Center C) :
    letI := RightExactModuleFunctor.abelian k C M N
    (𝟙_ (DualModuleCategory C N k) ⟶ centralActionObj (M := N) k Z) ≃ₗ[k]
      (𝟙_ (DualModuleCategory D K k) ⟶ centralActionObj (M := K) k ((J).obj Z)) := by
  letI := RightExactModuleFunctor.abelian k C M N
  let F := moritaHom k M exactN exactN
  let e := moritaHomEquivalence k M exactM exactN exactN faithful
  let a := (𝟙_ (DualModuleCategory C N k)).unmop
  let b := (centralActionObj (M := N) k Z).unmop
  let q := LinearEquiv.ofBijective (F.mapLinearMap k (X := a) (Y := b))
    (e.fullyFaithfulFunctor.map_bijective _ _)
  let r : F.obj a ≅ (𝟙_ (DualModuleCategory D K k)).unmop :=
    moritaHomUnitIso k M exactN
  let s : F.obj b ≅ (centralActionObj (M := K) k ((J).obj Z)).unmop :=
    ObjectProperty.isoMk _ (postTranslationIso k M N Z)
  let u := q ≪≫ₗ Linear.homCongr k r s
  exact {
    toFun f := (u f.unmop).mop
    invFun f := (u.symm f.unmop).mop
    left_inv f := Quiver.Hom.unmop_inj (u.symm_apply_apply f.unmop)
    right_inv f := Quiver.Hom.unmop_inj (u.apply_symm_apply f.unmop)
    map_add' f g := Quiver.Hom.unmop_inj (u.map_add f.unmop g.unmop)
    map_smul' r f := Quiver.Hom.unmop_inj (u.map_smul r f.unmop) }

end DualModuleCategory
end CatLib
