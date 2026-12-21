/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:11:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.SliceAction
public import CatLib.TensorCategory.Module.TransportMark

/-! # Restriction of a coherent action along a marked triangle -/

@[expose] public section
noncomputable section
namespace CatLib.SliceAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe v
variable {k : Type*} [Field k] {A B M H : Type*}
    [Category.{v} A] [Category* B] [Category.{v} M] [Category* H]
    [MonoidalCategory A] [MonoidalCategory B]
    [Abelian M] [Linear k M] [Abelian H] [Linear k H]
    [MonoidalLeftAction A M] [MonoidalLeftAction B H]
    (i : A ⥤ B) [i.Monoidal]
local notation "D" => DualModuleCategory A M k
variable (F : DualModuleCategory A M k ⥤ DualModuleCategory B H k) [F.Monoidal]
    (J : letI := RestrictAction.action i H; ModuleFunctor A M H)
local notation "R" => RestrictAction.restrict i
local notation "U" => (letI := RestrictAction.action i H; J.toFunctor)

open Functor.LeftLinear Functor.LaxLeftLinear
variable {i F J} (s : SliceAction i F J)
    {Z : Type*} [Category* Z] [MonoidalCategory Z]
    (G : Z ⥤ B) [G.Monoidal] (j : A ⥤ Z) [j.Monoidal]
    (p : j ⋙ G ≅ i) [p.hom.IsMonoidal]

include p s in
/-- If the acting category is changed compatibly with the marking,
the endofunctors still act coherently on the marked family. -/
theorem restrict :
    letI := RestrictAction.action G H
    letI := RestrictAction.action j H
    ∃ l : (U).LeftLinear A, Nonempty
      (SliceAction j (F ⋙ dualTensorFunctor k G H) { toFunctor := U, linear := l }) := by
  let := RestrictAction.action i H
  let := RestrictAction.action G H
  obtain ⟨l,h⟩ := MarkedTriangle.mark G j i p (U) J.linear
  let t := fun X => ModuleFunctor.forget.mapIso (s.iso X)
  let := RestrictAction.action j H
  let K : ModuleFunctor A M H := { toFunctor := U, linear := l }
  let Y := F ⋙ dualTensorFunctor k G H
  have e (X : D) : IsModuleNatTrans A
      (F := (K.comp (RestrictAction.restrict j (Y.obj X).unmop.obj)).toFunctor)
      (G := (X.unmop.obj.comp K).toFunctor) (t X).hom := by
    intro a m
    let L := (F.obj X).unmop.obj.toFunctor
    let f := (t X).hom
    let u := (U).obj m
    let n := X.unmop.obj.toFunctor.obj m
    let μ' := fun b x => (letI := RestrictAction.action i H; μₗ (C := A) (U) b x)
    have w := (letI := RestrictAction.action i H; (s.iso X).hom.comm a m)
    change (μₗ L (G.obj (j.obj a)) u ≫ L.map (μₗIso K.toFunctor a m).hom) ≫ f.app (a ⊙ₗ m) =
      G.obj (j.obj a) ⊴ₗ f.app m ≫ (μₗIso K.toFunctor a n).hom ≫ (U).map (μₗ X.unmop.obj.toFunctor a m)
    have hm : (μₗIso K.toFunctor a m).hom = p.hom.app a ⊵ₗ u ≫ μ' a m :=
      congrArg Iso.hom (h a m)
    have hn : (μₗIso K.toFunctor a n).hom = p.hom.app a ⊵ₗ (U).obj n ≫ μ' a n :=
      congrArg Iso.hom (h a n)
    rw [hm,hn,L.map_comp,← Category.assoc,← μₗ_naturality_left L,Category.assoc,Category.assoc,
      ← Category.assoc (μₗ L _ _),Category.assoc (p.hom.app a ⊵ₗ (U).obj n)]
    erw [action_exchange_assoc (p.hom.app a) (f.app m)]
    exact congrArg (fun g => p.hom.app a ⊵ₗ L.obj u ≫ g) w
  refine ⟨l,⟨{
    iso := fun X => ModuleFunctor.isoMk (t X)
      (e X) ((e X).inv _)
    natural := fun g m => s.natural g m
    unit := ?_
    tensor := ?_ }⟩⟩
  · intro m
    change (𝟙 _ ≫ (ε F).unmop.hom.hom.app ((U).obj m)) ≫ (t (𝟙_ (D))).hom.app m = _
    rw [Category.id_comp]
    exact s.unit m
  · intro X X' m
    change (𝟙 _ ≫ (μ F X X').unmop.hom.hom.app ((U).obj m)) ≫ (t (X ⊗ X')).hom.app m = _
    rw [Category.id_comp]
    exact s.tensor X X' m

end CatLib.SliceAction
