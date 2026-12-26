/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:32:25 +08:00
-/
module

public import CatLib.TensorCategory.Center.DeligneComparison
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.CategoryTheory.Abelian.DeligneExteriorExact
public import CatLib.CategoryTheory.Abelian.TensorSlices

/-! # The exterior Hom formula on Drinfeld centers (EGNO 8.6.3)

The usual exterior Hom formula identifies a morphism with a tensor.
Intertwining the crossing on `(U,𝟙)` makes every contraction in the second
factor a morphism in the first center. The tests `(𝟙,V)` give the other
condition. Hence the tensor comes from the tensor of the two central Hom spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open FusionCenter TensorSlices
open scoped CategoryTheory.Prod TensorProduct
set_option backward.isDefEq.respectTransparency false

universe l v
variable {k : Type l} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [MultitensorCategory k C] [MultitensorCategory k D]

section Cross
variable (k) (X Y : Center C) (U : C)

/-- Apply the arrow, then move past the test object. -/
def crossAfter : (X.1 ⟶ Y.1) →ₗ[k] (X.1 ⊗ U ⟶ U ⊗ Y.1) :=
  (Linear.rightComp k _ (Y.2.β U).hom).comp ((tensorRight U).mapLinearMap k)

/-- Move past the test object, then apply the arrow. -/
def crossBefore : (X.1 ⟶ Y.1) →ₗ[k] (X.1 ⊗ U ⟶ U ⊗ Y.1) :=
  (Linear.leftComp k _ (X.2.β U).hom).comp ((tensorLeft U).mapLinearMap k)

/-- Remove a tensor-unit test. -/
def stripUnit : (X.1 ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ Y.1) →ₗ[k] (X.1 ⟶ Y.1) :=
  (Linear.rightComp k _ (λ_ Y.1).hom).comp (Linear.leftComp k _ (ρ_ X.1).inv)

theorem stripUnit_after : (stripUnit k X Y).comp (crossAfter k X Y (𝟙_ C)) = LinearMap.id := by
  ext f
  change ((ρ_ X.1).inv ≫ f ▷ (𝟙_ C) ≫ (Y.2.β (𝟙_ C)).hom) ≫ (λ_ Y.1).hom = f
  rw [HalfBraiding.β_unit_hom]
  simp

theorem stripUnit_before : (stripUnit k X Y).comp (crossBefore k X Y (𝟙_ C)) = LinearMap.id := by
  ext f
  change ((ρ_ X.1).inv ≫ (X.2.β (𝟙_ C)).hom ≫ (𝟙_ C) ◁ f) ≫ (λ_ Y.1).hom = f
  rw [HalfBraiding.β_unit_hom]
  simp

end Cross

variable {P : Type (max (v+1) l)} [Category.{v} P] [MultitensorCategory k P]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P) [T.tensor.obj.Monoidal]
    (X Y : Center C) (Z W : Center D)

local notation "J" => T.tensor.obj
local notation "M" => T.tensor.mapTensor
local notation "A" => T.centerExterior.obj (X,Z)
local notation "B" => T.centerExterior.obj (Y,W)

/-- In the exterior Hom coordinates centrality becomes two simultaneous
tensor equations, one for each test object. -/
theorem crossing_equations (t : (X.1 ⟶ Y.1) ⊗[k] (Z.1 ⟶ W.1))
    (f : A ⟶ B) (hf : M _ _ _ _ t = f.f) (U : C) (V : D) :
    TensorProduct.map (crossAfter k X Y U) (crossAfter k Z W V) t =
      TensorProduct.map (crossBefore k X Y U) (crossBefore k Z W V) t := by
  have h₁ (x : (X.1 ⟶ Y.1) ⊗[k] (Z.1 ⟶ W.1)) :
      M _ _ _ _ x ▷ (J).obj (U,V) ≫ (B.2.β ((J).obj (U,V))).hom =
        μ (J) (X.1,Z.1) (U,V) ≫ M _ _ _ _
          (TensorProduct.map (crossAfter k X Y U) (crossAfter k Z W V) x) ≫
            δ (J) (U,V) (Y.1,W.1) := by
    induction x with
    | add a b ha hb => simp only [map_add, MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, RightExactBilinearFunctor.mapTensor_tmul,
        RightExactBilinearFunctor.mapTensor_tmul, centerExterior_crossing,
        μ_natural_left_assoc, ← (J).map_comp_assoc]
      rfl
  have h₂ (x : (X.1 ⟶ Y.1) ⊗[k] (Z.1 ⟶ W.1)) :
      (A.2.β ((J).obj (U,V))).hom ≫ (J).obj (U,V) ◁ M _ _ _ _ x =
        μ (J) (X.1,Z.1) (U,V) ≫ M _ _ _ _
          (TensorProduct.map (crossBefore k X Y U) (crossBefore k Z W V) x) ≫
            δ (J) (U,V) (Y.1,W.1) := by
    induction x with
    | add a b ha hb => simp only [map_add, MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp, Preadditive.comp_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, RightExactBilinearFunctor.mapTensor_tmul,
        RightExactBilinearFunctor.mapTensor_tmul, centerExterior_crossing, Category.assoc,
        Category.assoc, δ_natural_right, ← (J).map_comp_assoc]
      rfl
  apply (T.mapTensor_bijective_of_universal _ _ _ _).injective
  apply (cancel_mono (δ (J) (U,V) (Y.1,W.1))).mp
  apply (cancel_epi (μ (J) (X.1,Z.1) (U,V))).mp
  rw [← h₁, ← h₂, hf]
  exact f.comm _

/-- The ordinary tensor coordinates of a central morphism come from the
subspaces of central morphisms in the two factors. -/
theorem exists_central_coordinates (f : A ⟶ B) :
    ∃ t : (X ⟶ Y) ⊗[k] (Z ⟶ W),
      M _ _ _ _ (TensorProduct.map ((Center.forget C).mapLinearMap k)
        ((Center.forget D).mapLinearMap k) t) = f.f := by
  obtain ⟨t, ht⟩ :=
    (T.mapTensor_bijective_of_universal Y.1 W.1 X.1 Z.1).surjective f.f
  have he := T.crossing_equations X Y Z W t f ht
  suffices h : ∃ y : (X ⟶ Y) ⊗[k] (Z ⟶ W),
      TensorProduct.map ((Center.forget C).mapLinearMap k)
        ((Center.forget D).mapLinearMap k) y = t by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by rw [hy]; exact ht⟩
  apply TensorSlices.exists_preimage
    ((Center.forget C).mapLinearMap k) ((Center.forget D).mapLinearMap k)
    (fun _ _ h ↦ Center.ext _ _ h) (fun _ _ h ↦ Center.ext _ _ h)
  · intro φ
    refine ⟨⟨left φ t, ?_⟩, rfl⟩
    intro U
    have hs := congrArg (left (φ.comp (stripUnit k Z W))) (he U (𝟙_ D))
    rw [left_map, left_map, LinearMap.comp_assoc, LinearMap.comp_assoc,
      stripUnit_after, stripUnit_before, LinearMap.comp_id] at hs
    exact hs
  · intro φ
    refine ⟨⟨right φ t, ?_⟩, rfl⟩
    intro V
    have hs := congrArg (right (φ.comp (stripUnit k X Y))) (he (𝟙_ C) V)
    rw [right_map, right_map, LinearMap.comp_assoc, LinearMap.comp_assoc,
      stripUnit_after, stripUnit_before, LinearMap.comp_id] at hs
    exact hs

/-- Forgetting the central structure on the Hom tensor gives the ordinary
exterior Hom tensor followed by the original exterior map. -/
theorem centerExterior_mapTensor_f (t : (X ⟶ Y) ⊗[k] (Z ⟶ W)) :
    (T.centerExteriorBilinear.mapTensor X Y Z W t).f =
      M _ _ _ _ (TensorProduct.map ((Center.forget C).mapLinearMap k)
        ((Center.forget D).mapLinearMap k) t) := by
  induction t with
  | tmul a b =>
    rw [TensorProduct.map_tmul, RightExactBilinearFunctor.mapTensor_tmul,
      RightExactBilinearFunctor.mapTensor_tmul]
    rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ← ha, ← hb]
    rfl

/-- The exterior product on centers satisfies the full Hom formula, without
assuming the centers or the underlying categories semisimple. -/
theorem centerExterior_mapTensor_bijective :
    Function.Bijective (T.centerExteriorBilinear.mapTensor X Y Z W) := by
  constructor
  · intro a b h
    have e := congrArg Center.Hom.f h
    rw [T.centerExterior_mapTensor_f, T.centerExterior_mapTensor_f] at e
    have he := (T.mapTensor_bijective_of_universal _ _ _ _).injective e
    exact TensorProduct.map_injective_of_flat_flat
      ((Center.forget C).mapLinearMap k) ((Center.forget D).mapLinearMap k)
      (fun _ _ h ↦ Center.ext _ _ h) (fun _ _ h ↦ Center.ext _ _ h) he
  · intro f
    obtain ⟨a, ha⟩ := T.exists_central_coordinates X Y Z W f
    exact ⟨a, Center.ext _ _ ((T.centerExterior_mapTensor_f X Y Z W a).trans ha)⟩

end CatLib.DeligneTensorProduct
