/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:40:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaCompositionWitness
public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # Central translations under Morita duality

On the module category of functors from `M` to `N`, a central object
acts by translation on either side. The lineators identify these actions
and respect the crossing with postcomposition.

See EGNO, *Tensor Categories*, §§7.12–7.16, and
Kong–Zheng, *The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear FusionCenter
open RightExactModuleFunctor Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
local notation "R" => RightExactModuleFunctor C M N k
local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "A" => centerAction C M k ⋙ CenterOpposite.functor (DualModuleCategory C M k)
local notation "L" => centerAction C N k
local notation "K" => reversedFunctor (moritaHom k M hN hN)
local notation "W" => (A) ⋙ centerAction (D) (R) k
attribute [local instance] RightExactModuleFunctor.abelian
local instance moritaSourceTranslationRex (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance moritaTargetTranslationRex (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
variable [∀ F : (DualModuleCategory C M k)ᴹᵒᵖ, PreservesFiniteColimits (actionLeft (RightExactModuleFunctor C M N k) F)]

/-- The component on an equivariant functor is its inverse lineator. -/
def moritaCenterIsoObj (Z : Center C) :
    ((W).obj Z).1 ≅ (K).obj (((L).obj Z).1) := by
  let P := ((W).obj Z).1.unmop.obj
  let Q := ((K).obj (((L).obj Z).1)).unmop.obj
  let i : P.toFunctor ≅ Q.toFunctor :=
    NatIso.ofComponents (fun H => (ObjectProperty.isoMk _
      (ModuleFunctor.centralTranslationCrossing Z H.obj)).symm) (by
      intro H I f
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      change f.hom.hom.app (Z.1 ⊙ₗ m) ≫ δₗ I.obj.toFunctor Z.1 m =
        δₗ H.obj.toFunctor Z.1 m ≫ Z.1 ⊴ₗ f.hom.hom.app m
      apply (cancel_epi (μₗ H.obj.toFunctor Z.1 m)).mp
      rw [← assoc, f.hom.comm, assoc, μₗ_comp_δₗ, comp_id, μₗ_comp_δₗ_assoc])
  have h : IsModuleNatTrans (D) i.hom := by
    intro F H
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    let B := F.unmop.unmop.obj.toFunctor
    change ((𝟙 _ ≫ H.obj.toFunctor.map (μₗ B Z.1 m)) ≫ 𝟙 _) ≫
        (H.obj.toFunctor.map (δₗ B Z.1 m) ≫ δₗ H.obj.toFunctor Z.1 (B.obj m)) =
      δₗ H.obj.toFunctor Z.1 (B.obj m) ≫ 𝟙 _
    simp only [comp_id, id_comp, ← assoc, ← Functor.map_comp, μₗ_comp_δₗ]
    erw [H.obj.toFunctor.map_id, id_comp]
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := P) (G := Q) i h
    (IsModuleNatTrans.inv (C := D) i h))).mop

/-- Comparing translation before and after a module functor. -/
def moritaCenterIso :
    (W) ⋙ Center.forget _ ≅ ((L) ⋙ Center.forget _) ⋙ (K) := by
  refine NatIso.ofComponents (fun Z => moritaCenterIsoObj k M hN Z) ?_
  intro Z U f
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext H
  apply ModuleFunctor.Hom.ext
  ext m
  exact δₗ_naturality_left H.obj.toFunctor f.f m

variable [(moritaHom k M hN hN).IsEquivalence]

/-- The lineator comparison is monoidal and central. -/
theorem moritaHom_center :
    letI : (K).IsEquivalence :=
      inferInstanceAs (reversedEquivalence (moritaHom k M hN hN).asEquivalence).functor.IsEquivalence
    MonoidallyIsomorphic (W) ((L) ⋙ mapEquivalence (K)) := by
  let : (K).IsEquivalence :=
    inferInstanceAs (reversedEquivalence (moritaHom k M hN hN).asEquivalence).functor.IsEquivalence
  apply compareOver (K) (L) (W) (moritaCenterIso k M hN)
  · intro Z Y
    rw [MonoidalCategory.tensorHom_def]
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext H
    apply ModuleFunctor.Hom.ext
    ext m
    let B := H.obj.toFunctor
    let b := (β_ ((centerAction C M k).obj Z) ((centerAction C M k).obj Y)).inv.f.unmop.hom.hom.app m
    have hb : b = (centralActionIso Y Z.1 m).hom := by
      apply (cancel_mono (centralActionIso Y Z.1 m).inv).mp
      rw [Iso.hom_inv_id]
      exact congrArg (fun g => g.f.unmop.hom.hom.app m)
        (β_ ((centerAction C M k).obj Z) ((centerAction C M k).obj Y)).inv_hom_id
    change (𝟙 _ ≫ B.map (b ≫ (αₗ Z.1 Y.1 m).inv)) ≫
      δₗ B (Z.1 ⊗ Y.1) m = _
    change _ =
      ((B.map (centralActionIso Y Z.1 m).hom ≫ δₗ B Z.1 (Y.1 ⊙ₗ m)) ≫
        Z.1 ⊴ₗ δₗ B Y.1 m) ≫ 𝟙 _ ≫ (αₗ Z.1 Y.1 (B.obj m)).inv
    rw [hb, id_comp, id_comp, Functor.map_comp, assoc, assoc, assoc]
    exact congrArg (_ ≫ ·) (δₗ_associativity_inv B Z.1 Y.1 m).symm
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext H
  apply ModuleFunctor.Hom.ext
  ext m
  let B := H.obj.toFunctor
  let V := S.unmop.obj.toFunctor
  change (V.map (δₗ B Z.1 m) ≫ δₗ V Z.1 (B.obj m)) ≫ 𝟙 _ ≫ μₗ V Z.1 (B.obj m) =
    𝟙 _ ≫ V.map (δₗ B Z.1 m) ≫ 𝟙 _
  rw [id_comp, id_comp, assoc, δₗ_comp_μₗ, comp_id]

end CatLib.DualModuleCategory
