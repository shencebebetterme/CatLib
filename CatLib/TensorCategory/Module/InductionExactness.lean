/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:00:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.InductionProduct
public import CatLib.TensorCategory.Module.InducedLinearity
public import CatLib.TensorCategory.Module.RelativeDeligneSource

/-! # Exactness of the induced action, Etingof–Gelaki 2.14 and 2.15 -/

@[expose] public section
noncomputable section
namespace CatLib.InducedModule
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LeftLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4096
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction LeftActionModules.rightAction
universe v u
open RightModules FiniteTensorCategory
attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable {k : Type*} [Field k] {C : Type*} {B : Type u} [Category.{v} C] [Category.{v} B]
    [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    (F : C ⥤ B) [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (R : Mon C)
set_option quotPrecheck false
local notation "W" => RightModules (F.mapMon.obj R).X

attribute [local instance] Bimodule.linearModuleCategory
variable {M : Type*} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (G : ModuleEquivalence C M (RightModules R.X))

def inducedSlice :
    letI := RestrictAction.action F (W)
    RightExactModuleFunctor C M (W) k := by
  letI := RestrictAction.action F (W)
  let J := imageSlice (k := k) F R
  let : G.toFunctor.Linear k := ModuleFunctor.linearOfAction k G.toModuleFunctor
  exact ⟨G.toModuleFunctor.comp J.obj,
    rightExactLinear_comp k (W) (F := G.toFunctor)
      ⟨inferInstanceAs (PreservesFiniteColimits G.toFunctor),inferInstance⟩ J.property⟩

local notation "I" => imageSlice (k := k) F R
local notation "J" => inducedSlice F R G
local notation "V" => paired F (I)
local notation "U" => paired F (J)

theorem universal :
    letI := RestrictAction.right F B
    ∀ (D : Type (max v u)) [Category.{v} D] [Abelian D] [Linear k D],
      (relativeDeligneRestriction D k (U)).IsEquivalence := by
  let := RestrictAction.right F B
  let : G.toFunctor.Linear k := ModuleFunctor.linearOfAction k G.toModuleFunctor
  let K : ModuleEquivalence Cᴹᵒᵖ B B := {
    toModuleFunctor := ModuleFunctor.id _ _
    isEquivalence := inferInstanceAs (𝟭 B).IsEquivalence }
  let : K.toFunctor.Linear k := inferInstanceAs ((𝟭 B).Linear k)
  let T := (imageProduct.{v,max v u} (k := k) F R).ofSourceEquivalence K G
  have e : T.tensor.obj ≅ (U).obj := by
    refine BalancedBifunctor.isoMk (Iso.refl _) ?_
    intro b x m
    change ((V).obj.toFunctor.map (𝟙 _ ×ₘ 𝟙 _) ≫
      ((V).obj.balance b x (G.toFunctor.obj m)).hom ≫
      (V).obj.toFunctor.map (𝟙 b ×ₘ μₗ G.toFunctor x m)) ≫ 𝟙 _ =
      𝟙 _ ≫ ((U).obj.balance b x m).hom
    rw [show (𝟙 _ ×ₘ 𝟙 _) = 𝟙 _ from rfl,CategoryTheory.Functor.map_id,Category.id_comp,
      Category.comp_id,Category.id_comp,balance,balance,Category.assoc]
    change _ ≫ _ ≫ (𝟙 b ⊙ₗₘ (laxImage F R).map (μₗ G.toFunctor x m)) =
      _ ≫ b ⊴ₗ ((constraint F (I) x _).hom ≫ (laxImage F R).map (μₗ G.toFunctor x m))
    rw [id_actionHom,actionHomRight_comp]
    rfl
  intro D _ _ _
  let := T.universal D
  apply Functor.isEquivalence_of_iso (F := relativeDeligneRestriction D k T.tensor)
  refine NatIso.ofComponents (fun H => ObjectProperty.isoMk _
    ((BalancedBifunctor.postcomposition H.obj).mapIso e)) ?_
  intro H H' f
  apply ObjectProperty.hom_ext
  apply BalancedBifunctor.Hom.ext
  ext z
  exact (f.hom.naturality (e.hom.hom.app z)).symm

variable [IsAlgClosed k] [F.Full] [FiniteAbelianCategory k M]

/-- The induced product exists with its canonical action and is exact,
also for decomposable M. No quotient tensor functor is needed. -/
theorem exists_exact (ex : IsExactModuleAction C M) :
    ∃ (A : Mon C) (H : ModuleEquivalence C M (RightModules A.X)),
      IsExactModuleAction B (RightModules (F.mapMon.obj A).X) ∧
      (letI := RestrictAction.right F B
       ∀ (D : Type (max v u)) [Category.{v} D] [Abelian D] [Linear k D],
         (relativeDeligneRestriction D k (paired F (inducedSlice F A H))).IsEquivalence) := by
  obtain ⟨A,ss,⟨H⟩⟩ := exists_semisimple_regular k ex
  exact ⟨A,H,exact_of_semisimple_regular k _ (semisimple_map_regular k F A.X ss),universal F A H⟩

variable {N : Type (max v u)} [Category.{v} N] [Abelian N] [Linear k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (L : letI := RestrictAction.action F N; RightExactModuleFunctor C M N k)

/-- Etingof–Gelaki, Proposition 2.14 and Question 2.15. In any realization
of B ⊠_C M by a universal balanced B-action on a C-linear functor M → N,
the B-action on N is exact. -/
theorem exact (ex : IsExactModuleAction C M)
    (univ : letI := RestrictAction.right F B
      ∀ (D : Type (max v u)) [Category.{v} D] [Abelian D] [Linear k D],
        (relativeDeligneRestriction D k (paired F L)).IsEquivalence) :
    IsExactModuleAction B N := by
  let := RestrictAction.right F B
  obtain ⟨A,H,e,h⟩ := exists_exact F ex
  let S : RelativeDeligneTensorProduct.{v,max v u} (C := C) (M := B) (N := M)
      (P := N) k := ⟨paired F L,univ⟩
  let T : RelativeDeligneTensorProduct.{v,max v u} (C := C) (M := B) (N := M)
      (P := RightModules (F.mapMon.obj A).X) k := ⟨paired F (inducedSlice F A H),h⟩
  let E := S.comparison T
  obtain ⟨lin,_⟩ := linear F L (inducedSlice F A H) E.functor
    (S.comparisonTensorIso T) univ ⟨inferInstanceAs (PreservesFiniteColimits E.functor),
      inferInstanceAs ((S.comparison T).functor.Linear k)⟩
  intro X p n
  apply (E.map_projective_iff _).mp
  exact Projective.of_iso (μₗIso E.functor X n) (e X p (E.functor.obj n))

end CatLib.InducedModule
