/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:31:38 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.CenterInduction
public import CatLib.TensorCategory.ExactSequence.Centrality.Transport

/-! # Recovering the central lift of the kernel from the center action -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category FusionCenter TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

section
variable {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]

theorem TensorFunctor.Swaps.of_iso {F H : B ⥤ D} [F.Monoidal] [H.Monoidal]
    (i : F ≅ H) [i.hom.IsMonoidal] {X Y : B} {f : X ⊗ Y ⟶ Y ⊗ X}
    (p : Swaps (μ H X Y ≫ H.map f ≫ δ H Y X)) :
    Swaps (μ F X Y ≫ F.map f ≫ δ F Y X) := by
  have e := p.conjugate (i.app X) (i.app Y)
  have w : δ H Y X ≫ (i.inv.app Y ⊗ₘ i.inv.app X) = i.inv.app _ ≫ δ F Y X := by
    apply (cancel_epi (μ H Y X)).mp
    rw [μ_δ_assoc,← assoc,NatTrans.IsMonoidal.tensor,assoc,μ_δ,comp_id]
  simp only [Iso.app_hom,Iso.app_inv,assoc,← NatTrans.IsMonoidal.tensor_assoc,
    ← i.hom.naturality_assoc,w,Iso.hom_inv_id_app_assoc] at e
  exact e

omit [MonoidalCategory B] in
theorem RelativeCenter.swaps_of_essSurj (W : B ⥤ C) [W.EssSurj]
    {F : C ⥤ D} [F.Monoidal] (Z : RelativeCenter F)
    (s : ∀ X, Swaps (Z.2.β (W.obj X)).hom) (Y : C) : Swaps (Z.2.β Y).hom := by
  let i := (W.objObjPreimageIso Y).symm
  have e := (s (W.objPreimage Y)).conjugate (Iso.refl _) (F.mapIso i)
  simp only [Iso.refl_hom,Iso.refl_inv,Functor.mapIso_hom,Functor.mapIso_inv,
    id_tensorHom,tensorHom_id] at e
  rw [← assoc,Z.2.naturality,assoc,← comp_whiskerRight,
    ← F.map_comp,i.hom_inv_id,F.map_id,id_whiskerRight,comp_id] at e
  exact e

end

namespace EquivariantObject.CenterAction
open scoped CenterAction
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [TensorCategory k D] {G : Type} [Group G]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]

include k in
theorem swaps_of_trivial {Z : Center D} (t : IsSumOfTensorUnits Z) (Y : D) :
    Swaps (Z.2.β Y).hom := by
  have sur : Function.Surjective ((Center.forget D).map (X := Z) (Y := 𝟙_ (Center D))) := by
    apply t.matrix _ IsSumOfTensorUnits.unit
    intro f
    obtain ⟨r,hr⟩ := (IsTensorCategory.unit_scalars (k := k) (C := D)).surjective (End.of f)
    refine ⟨r • 𝟙 _,?_⟩
    rw [Functor.map_smul,(Center.forget D).map_id]
    exact congrArg End.asHom hr
  intro p
  obtain ⟨a,rfl⟩ := sur p
  have e := a.comm Y
  change a.f ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv = (Z.2.β Y).hom ≫ Y ◁ a.f at e
  change (Z.2.β Y).hom ≫ Y ◁ a.f ≫ _ = _
  rw [← Category.assoc,← e,Category.assoc,Category.assoc,Iso.inv_hom_id,comp_id]
  rfl

set_option maxHeartbeats 800000 in
theorem kernel (W : EquivariantObject G D ⥤ C) [W.Monoidal] [W.IsEquivalence]
    {F : C ⥤ D} [F.Monoidal] (i : W ⋙ F ≅ forget G D) [i.hom.IsMonoidal]
    {Z : EquivariantObject G (Center D)} (t : tensorKernel (forget G (Center D)) Z) :
    tensorKernel (RelativeCenter.push F) ((comparison G D ⋙ FusionCenter.mapEquivalence W).obj Z) := by
  let X := (comparison G D).obj Z
  let P := (RelativeCenter.push F).obj ((FusionCenter.mapEquivalence W).obj X)
  have v : IsSumOfTensorUnits P.1 :=
    (IsSumOfTensorUnits.map (Center.forget D) t).iso (i.app X.1).symm
  have s (Y : EquivariantObject G D) : Swaps (P.2.β (W.obj Y)).hom := by
    have h := Swaps.of_iso i (X := X.1) (Y := Y) (f := (X.2.β Y).hom)
      (by
        change Swaps (𝟙 _ ≫ (Z.obj.2.β Y.obj).hom ≫ 𝟙 _)
        rw [id_comp,comp_id]
        exact swaps_of_trivial k t _)
    change Swaps (μ F (W.obj X.1) (W.obj Y) ≫
      F.map ((((FusionCenter.mapEquivalence W).obj X).2.β (W.obj Y)).hom) ≫ δ F _ _)
    rw [mapEquivalence_crossing]
    simpa only [comp_μ,comp_δ,Functor.comp_map,Category.assoc,F.map_comp] using! h
  apply (RelativeCenter.trivial_iff k (P := P) v).mpr
  intro p
  refine ⟨⟨p,fun Y => ?_⟩,rfl⟩
  change p ▷ F.obj Y ≫ (λ_ _).hom ≫ (ρ_ _).inv = (P.2.β Y).hom ≫ F.obj Y ◁ p
  rw [← Category.assoc,← RelativeCenter.swaps_of_essSurj W P s Y p]
  simp only [Category.assoc,Iso.hom_inv_id,comp_id]

end EquivariantObject.CenterAction
end CatLib
