/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:01:24 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Cocommutative
public import CatLib.TensorCategory.ExactSequence.Fiber
public import CatLib.TensorCategory.Tannaka.RegularBasis

/-! # Central lifts and the flip on the kernel fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace TensorExactSequence
open UnitHom.Small Functor.LaxMonoidal Functor.Monoidal Tannaka
open scoped TensorProduct
section
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [TensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F

omit [i.Additive] [IsTensorFunctor k i] [F.Additive] [IsTensorFunctor k F] in
theorem fiber_tensor (X Y : B) (u : 𝟙_ D ⟶ (J).obj X) (v : 𝟙_ D ⟶ (J).obj Y) :
    (μ (W) X Y) (coord k _ u ⊗ₜ[k] coord k _ v) =
      coord k _ ((λ_ _).inv ≫ (u ⊗ₘ v) ≫ μ (J) X Y) := by
  change (functor k).map (μ (J) X Y) (tensorator k _ _ _) = _
  rw [tensorator_coord,map_coord,assoc]

end

variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [TensorCategory k B] [FiniteTensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F

open RelativeCenter RelativeHalfBraiding
variable {L : D ⥤ C} (a : L ⊣ F)

omit [TensorCategory k B] [i.Monoidal] [i.Additive] [IsTensorFunctor k i] in
include s a in
theorem flip_map (h : IsNormalTensorFunctor (push F)) (X Y : B) :
    ∃ f : i.obj X ⊗ i.obj Y ⟶ i.obj Y ⊗ i.obj X,
    ∀ (u : 𝟙_ D ⟶ (J).obj X) (v : 𝟙_ D ⟶ (J).obj Y),
      (u ⊗ₘ v) ≫ μ F _ _ ≫ F.map f = (v ⊗ₘ u) ≫ μ F _ _ := by
  obtain ⟨Z,t,⟨j⟩⟩ := kernel_surjective k a h (i.obj X) (s.trivial X)
  refine ⟨j.inv ▷ i.obj Y ≫ (Z.2.β (i.obj Y)).hom ≫ i.obj Y ◁ j.hom,fun u v => ?_⟩
  obtain ⟨w,e⟩ := full_trivial k (P := 𝟙_ (RelativeCenter F)) IsSumOfTensorUnits.unit t
    (u ≫ F.map j.inv)
  change w.f = _ at e
  have eq := w.comm (i.obj Y)
  change w.f ▷ F.obj (i.obj Y) ≫ (mapCrossing F (Z.2.β (i.obj Y))).hom =
    ((λ_ _).hom ≫ (ρ_ _).inv) ≫ F.obj (i.obj Y) ◁ w.f at eq
  rw [e,mapCrossing_hom,assoc] at eq
  have t' := congrArg (fun p => p ≫ μ F (i.obj Y) Z.1) eq
  simp only [assoc,δ_μ,comp_id] at t'
  change 𝟙_ D ⟶ F.obj (i.obj X) at u
  change 𝟙_ D ⟶ F.obj (i.obj Y) at v
  have t'' := congrArg (fun p => p ≫ F.map (i.obj Y ◁ j.hom)) t'
  simp only [assoc,← μ_natural_right,← whiskerLeft_comp_assoc,← F.map_comp j.inv j.hom,
    j.inv_hom_id,F.map_id] at t''
  erw [F.map_comp,F.map_comp,← μ_natural_left_assoc,tensorHom_def',assoc,
    ← comp_whiskerRight_assoc,t'',comp_id,MonoidalCategory.tensorHom_def,assoc]
  erw [leftUnitor_naturality_assoc,rightUnitor_inv_naturality_assoc,unitors_equal,
    Iso.hom_inv_id_assoc]
  rfl

omit [i.Additive] [IsTensorFunctor k i] in
include a in
theorem lifts_flip (h : IsNormalTensorFunctor (push F)) :
    letI := s.fiberMonoidal k
    LiftsFlip (W) := by
  let := s.fiberMonoidal k
  let := s.full
  intro X Y
  obtain ⟨f,w⟩ := s.flip_map k a h X Y
  let g := (μIso i X Y).inv ≫ f ≫ μ i Y X
  refine ⟨i.preimage g,?_⟩
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  obtain ⟨u,rfl⟩ := (coord k ((J).obj X)).surjective x
  obtain ⟨v,rfl⟩ := (coord k ((J).obj Y)).surjective y
  change (functor k).map (F.map (i.map (i.preimage g)))
    ((μ (W) X Y) (coord k _ u ⊗ₜ[k] coord k _ v)) =
      (μ (W) Y X) (coord k _ v ⊗ₜ[k] coord k _ u)
  erw [fiber_tensor,fiber_tensor,map_coord,Functor.map_preimage]
  unfold g
  erw [comp_μ,comp_μ,assoc,assoc,assoc,F.map_comp,F.map_comp,
    ← F.map_comp_assoc (μ i X Y),μIso_inv,μ_δ,F.map_id,id_comp,← assoc (μ F _ _),
    ← assoc (u ⊗ₘ v) (μ F _ _ ≫ F.map f),w,assoc]
  rfl

end TensorExactSequence
end CatLib
