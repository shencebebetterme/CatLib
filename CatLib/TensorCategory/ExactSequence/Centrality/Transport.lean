/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:22:05 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Swap

/-! # Transport of a lifted swap under equivalences of tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace TensorFunctor

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

theorem Swaps.reflect (K : D ⥤ E) [K.Monoidal] [K.Faithful] {X Y : D}
    {f : X ⊗ Y ⟶ Y ⊗ X} (h : Swaps (μ K X Y ≫ K.map f ≫ δ K Y X)) : Swaps f := by
  intro p
  apply K.map_injective
  apply (cancel_epi (μ K X Y)).mp
  simp only [K.map_comp,map_rightUnitor,map_leftUnitor,← δ_natural_right_assoc,
    ← δ_natural_left_assoc,μ_δ_assoc]
  simpa only [whiskerLeft_comp,comp_whiskerRight,assoc] using h (K.map p ≫ η K)

variable [Abelian D] [Abelian E]

def CanSwap (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∀ X Y, IsSumOfTensorUnits (F.obj X) →
    ∃ f : X ⊗ Y ⟶ Y ⊗ X, Swaps (μ F X Y ≫ F.map f ≫ δ F Y X)

theorem CanSwap.reflect {F : C ⥤ D} [F.Monoidal] (K : D ⥤ E) [K.Monoidal] [K.Additive]
    [K.Faithful] (h : CanSwap (F ⋙ K)) : CanSwap F := by
  intro X Y v
  obtain ⟨f,p⟩ := h X Y (v.map K)
  refine ⟨f,Swaps.reflect K ?_⟩
  simpa only [comp_μ,comp_δ,Functor.comp_map,assoc,K.map_comp] using p

omit [Abelian D] in
theorem CanSwap.pre {U : D ⥤ E} [U.Monoidal] (J : C ⥤ D) [J.Full] [J.Monoidal]
    (h : CanSwap U) : CanSwap (J ⋙ U) := by
  intro X Y v
  obtain ⟨f,p⟩ := h (J.obj X) (J.obj Y) v
  refine ⟨J.preimage (δ J X Y ≫ f ≫ μ J Y X),?_⟩
  simp only [comp_μ,comp_δ,Functor.comp_map,Functor.map_preimage,assoc]
  simp only [U.map_comp,assoc]
  rw [← U.map_comp_assoc (μ J X Y),μ_δ,U.map_id,id_comp,
    ← U.map_comp_assoc (μ J Y X),μ_δ,U.map_id,id_comp]
  exact p

theorem CanSwap.of_iso {F H : C ⥤ D} [F.Monoidal] [H.Monoidal] (i : F ≅ H)
    [i.hom.IsMonoidal] (h : CanSwap H) : CanSwap F := by
  intro X Y v
  obtain ⟨f,p⟩ := h X Y (v.iso (i.app X))
  refine ⟨f,?_⟩
  have e := p.conjugate (i.app X) (i.app Y)
  have w : δ H Y X ≫ (i.inv.app Y ⊗ₘ i.inv.app X) = i.inv.app _ ≫ δ F Y X := by
    apply (cancel_epi (μ H Y X)).mp
    rw [μ_δ_assoc,← assoc,NatTrans.IsMonoidal.tensor,assoc,μ_δ,comp_id]
  simp only [Iso.app_hom,Iso.app_inv,assoc,← NatTrans.IsMonoidal.tensor_assoc,
    ← i.hom.naturality_assoc,w,Iso.hom_inv_id_app_assoc] at e
  exact e

end
end TensorFunctor
end CatLib
