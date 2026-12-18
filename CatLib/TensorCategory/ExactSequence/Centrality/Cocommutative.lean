/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:56:24 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Kernel
public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfAdjunction

/-! # Cocommutativity and the central coalgebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace Bimonad
variable {D : Type*} [Category* D] [MonoidalCategory D] (T : Monad D) [IsBimonad T]

/-- The two coactions of T(1) agree after evaluating at any functional. -/
def Cocommutative : Prop := ∀ (x : T.obj (𝟙_ D) ⟶ 𝟙_ D) (V : D),
    T.map (λ_ V).inv ≫ δ T.toFunctor (𝟙_ D) V ≫ x ▷ T.obj V ≫ (λ_ _).hom =
    T.map (ρ_ V).inv ≫ δ T.toFunctor V (𝟙_ D) ≫ T.obj V ◁ x ≫ (ρ_ _).hom

def Balanced (x : T.obj (𝟙_ D) ⟶ 𝟙_ D) (V : D) (r : T.obj V ⟶ V) : Prop :=
    T.map (λ_ V).inv ≫ δ T.toFunctor (𝟙_ D) V ≫ T.obj (𝟙_ D) ◁ r ≫ x ▷ V ≫ (λ_ _).hom =
    T.map (ρ_ V).inv ≫ δ T.toFunctor V (𝟙_ D) ≫ r ▷ T.obj (𝟙_ D) ≫ V ◁ x ≫ (ρ_ _).hom

theorem Cocommutative.balanced (h : Cocommutative T) (x : T.obj (𝟙_ D) ⟶ 𝟙_ D)
    (V : D) (r : T.obj V ⟶ V) : Balanced T x V r := by
  unfold Balanced
  rw [whisker_exchange_assoc x r,← whisker_exchange_assoc r x,
    leftUnitor_naturality,rightUnitor_naturality]
  simpa only [assoc] using congrArg (fun f => f ≫ r) (h x V)

theorem of_free (h : ∀ x V, Balanced T x (T.obj V) (T.μ.app V)) : Cocommutative T := by
  intro x V
  have e := congrArg (fun f => T.map (T.η.app V) ≫ f) (h x V)
  rw [← T.map_comp_assoc,leftUnitor_inv_naturality,T.map_comp,assoc,
    ← T.map_comp_assoc (T.η.app V),rightUnitor_inv_naturality,T.map_comp,assoc] at e
  rw [← δ_natural_right_assoc,← δ_natural_left_assoc,← whiskerLeft_comp_assoc,
    ← comp_whiskerRight_assoc,T.right_unit,whiskerLeft_id,id_whiskerRight,id_comp,id_comp] at e
  exact e

end Bimonad

namespace RelativeCenter
open scoped Bimonad
open TensorFunctor RelativeHalfBraiding
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [RigidCategory C] {F : C ⥤ D} [F.Monoidal] {L : D ⥤ C} (a : L ⊣ F)
    [L.OplaxMonoidal] [a.IsMonoidal]

local notation "T" => a.toMonad
local notation "U" => 𝟙_ (RelativeCenter F)

theorem left_operator (V : D) (X : C) :
    Bimonad.Adjunction.left a V X = (rightProjection a V X).hom := by
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,unit_rightProjection]
  apply (cancel_mono (δ F _ _)).mp
  erw [Bimonad.Adjunction.left,F.map_comp,assoc,assoc,assoc,← δ_natural_right,μ_δ,comp_id]
  rw [← assoc (F.map _)]
  change (T).η.app _ ≫ δ (T).toFunctor _ _ ≫ _ = _
  erw [IsBimonad.unit_tensor_assoc,tensorHom_comp_whiskerLeft]
  change (a.unit.app V ⊗ₘ (a.unit.app (F.obj X) ≫ F.map (a.counit.app X))) = _
  erw [a.right_triangle_components,tensorHom_id]
  rfl

theorem right_operator (X : C) (V : D) :
    Bimonad.Adjunction.right a X V = (leftProjection a X V).hom := by
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,unit_leftProjection]
  apply (cancel_mono (δ F _ _)).mp
  erw [Bimonad.Adjunction.right,F.map_comp,assoc,assoc,assoc,← δ_natural_left,μ_δ,comp_id]
  rw [← assoc (F.map _)]
  change (T).η.app _ ≫ δ (T).toFunctor _ _ ≫ _ = _
  erw [IsBimonad.unit_tensor_assoc,tensorHom_comp_whiskerRight]
  change ((a.unit.app (F.obj X) ≫ F.map (a.counit.app X)) ⊗ₘ a.unit.app V) = _
  erw [a.right_triangle_components,id_tensorHom]
  rfl


theorem balanced_iff (x : F.obj (L.obj (𝟙_ D)) ⟶ 𝟙_ D) (X : C) :
    Bimonad.Balanced (T) x (F.obj X) (F.map (a.counit.app X)) ↔
      x ▷ F.obj X ≫ ((U).2.β X).hom =
        (mapCrossing F (adjointCrossing a U X)).hom ≫ F.obj X ◁ x := by
  have l : δ (T).toFunctor (𝟙_ D) (F.obj X) ≫ (T).obj (𝟙_ D) ◁ F.map (a.counit.app X) =
      F.map (rightProjection a (𝟙_ D) X).hom ≫ δ F _ _ := by
    change (F.map (δ L _ _) ≫ δ F _ _) ≫ F.obj _ ◁ _ = _
    rw [assoc,δ_natural_right,← left_operator,Bimonad.Adjunction.left,F.map_comp,assoc]
    rfl
  have r : δ (T).toFunctor (F.obj X) (𝟙_ D) ≫ F.map (a.counit.app X) ▷ (T).obj (𝟙_ D) =
      F.map (leftProjection a X (𝟙_ D)).hom ≫ δ F _ _ := by
    change (F.map (δ L _ _) ≫ δ F _ _) ≫ _ ▷ F.obj _ = _
    rw [assoc,δ_natural_left,← right_operator,Bimonad.Adjunction.right,F.map_comp,assoc]
    rfl
  unfold Bimonad.Balanced
  rw [← assoc (δ _ _ _),l,← assoc (δ (T).toFunctor _ _),r]
  let p := F.map (L.map (λ_ (F.obj X)).inv) ≫ F.map (rightProjection a (𝟙_ D) X).hom ≫
    δ F (L.obj (𝟙_ D)) X
  rw [← cancel_epi p,← cancel_mono (ρ_ (F.obj X)).hom]
  change _ ↔ (p ≫ x ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv) ≫ _ =
    (p ≫ (mapCrossing F (adjointCrossing a U X)).hom ≫ F.obj X ◁ x) ≫ _
  have e : p ≫ (mapCrossing F (adjointCrossing a U X)).hom =
      (T).map (ρ_ (F.obj X)).inv ≫ F.map (leftProjection a X (𝟙_ D)).hom ≫ δ F _ _ := by
    unfold p
    erw [mapCrossing_hom,assoc,assoc,δ_μ_assoc]
    change _ ≫ _ ≫ F.map ((rightProjection a (𝟙_ D) X).inv ≫
      L.map ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (leftProjection a X (𝟙_ D)).hom) ≫ _ = _
    rw [F.map_comp,assoc,← F.map_comp_assoc (rightProjection _ _ _).hom,
      Iso.hom_inv_id,F.map_id,id_comp,F.map_comp,assoc,← F.map_comp_assoc,← L.map_comp,
      Iso.inv_hom_id_assoc]
    rfl
  rw [← assoc p _ (F.obj X ◁ x),e]
  simp only [p,assoc,Iso.inv_hom_id,comp_id]
  rfl

theorem cocommutative_iff_projections :
    Bimonad.Cocommutative (T) ↔
      Function.Surjective ((forget F).map
        (X := (push F).obj (adjointObj a U)) (Y := U)) := by
  constructor
  · intro h x
    exact ⟨⟨x,fun X => (balanced_iff a x X).mp (h.balanced _ x _ _)⟩,rfl⟩
  · intro h
    apply Bimonad.of_free
    intro x V
    obtain ⟨g,e⟩ := h x
    change g.f = x at e
    subst x
    exact (balanced_iff a g.f (L.obj V)).mpr (g.comm _)

end RelativeCenter

namespace RelativeCenter
open scoped Bimonad
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D} [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

/-- Bruguières–Natale, Theorem 3.6. Dominance is unnecessary. -/
theorem central_iff_cocommutative (n : IsNormalTensorFunctor F) :
    letI := a.leftAdjointOplaxMonoidal
    Central k b ↔ Bimonad.Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  let := CentralEnd.finiteTensor k C
  let := tensor (F := F) k
  let := (liftRight b).2.isLeftAdjoint
  exact (central_iff k a b n).trans <| (IsNormalTensorFunctor.iff_left k
    (liftAdjunction a).2).trans <| (trivial_iff k
      (P := (push F).obj (adjointObj a (𝟙_ (RelativeCenter F))))
      (n.trivial_left k a)).trans (cocommutative_iff_projections a).symm

end RelativeCenter

namespace RelativeCenter
open scoped Bimonad
open Functor.LaxMonoidal Functor.Monoidal RelativeHalfBraiding BraidedCategory
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] [BraidedCategory C] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

theorem braided_crossing (X : C) :
    adjointCrossing a (𝟙_ (RelativeCenter F)) X = β_ (L.obj (𝟙_ D)) X := by
  apply crossing_ext a (𝟙_ (RelativeCenter F))
  rw [← mapCrossing_hom,unit_adjointCrossing]
  change ((λ_ _).hom ≫ (ρ_ _).inv) ≫ _ = a.unit.app (𝟙_ D) ▷ F.obj X ≫
    μ F _ _ ≫ F.map (β_ (L.obj (𝟙_ D)) X).hom ≫ _
  erw [Functor.LaxBraided.braided_assoc,μ_δ,comp_id,braiding_naturality_left,
    braiding_tensorUnit_left]
  rfl

variable [F.Additive] [IsTensorFunctor k F]
include a in
/-- Proposition 4.1. Every braided exact sequence is central. -/
theorem central_of_braided (n : IsNormalTensorFunctor F) : Central k b := by
  let := a.leftAdjointOplaxMonoidal
  apply (central_iff_cocommutative k a b n).mpr
  apply (cocommutative_iff_projections a).mpr
  intro f
  change F.obj (L.obj (𝟙_ D)) ⟶ 𝟙_ D at f
  refine ⟨⟨f,fun X => ?_⟩,rfl⟩
  change f ▷ F.obj X ≫ (λ_ _).hom ≫ (ρ_ _).inv =
    (mapCrossing F (adjointCrossing a (𝟙_ (RelativeCenter F)) X)).hom ≫ _ ◁ f
  erw [braided_crossing,mapCrossing_hom,Functor.LaxBraided.braided_assoc,μ_δ,comp_id]
  simpa only [braiding_tensorUnit_left, Iso.trans_hom, Iso.symm_hom] using!
    braiding_naturality_left f (F.obj X)

end RelativeCenter
end CatLib
