/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:39:22 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Tensor

/-! # Convolution in the algebra of functions on the group scheme -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace TensorExactSequence
open MatrixCoefficient UnitHom.Small IsSumOfTensorUnits
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [FiniteTensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L : D ⥤ C} (a : L ⊣ F)
local notation "W" => fiber k (i := i) (F := F)
local notation "J" => i ⋙ F
local notation "T" => a.toMonad
local notation "P" => L.obj (𝟙_ D)
local notation "K" => F.obj (P)
local notation "U" => 𝟙_ D

open scoped Bimonad

omit [i.Additive] [IsTensorFunctor k i] [F.Additive] [IsTensorFunctor k F] in
theorem coefficient_tensor (X : B) (e : i.obj X ≅ L.obj (𝟙_ D)) :
    letI := a.leftAdjointOplaxMonoidal
    let v := a.homEquiv _ _ e.inv
    F.map ((a.homEquiv _ _).symm ((λ_ _).inv ≫ (v ⊗ₘ v) ≫ μ (J) X X)) ≫
      δ (J) X X ≫ (F.map e.hom ⊗ₘ F.map e.hom) =
    (T).map (λ_ _).inv ≫ δ (T).toFunctor (𝟙_ D) (𝟙_ D) := by
  let := a.leftAdjointOplaxMonoidal
  let v := a.homEquiv _ _ e.inv
  let x := a.unit.app (𝟙_ D)
  have t : (v ⊗ₘ v) ≫ μ (J) X X = (x ⊗ₘ x) ≫ μ F _ _ ≫
      F.map ((e.inv ⊗ₘ e.inv) ≫ μ i X X) := by
    change ((x ≫ F.map e.inv) ⊗ₘ (x ≫ F.map e.inv)) ≫ _ = _
    rw [comp_μ,← tensorHom_comp_tensorHom_assoc,μ_natural_assoc,F.map_comp]
  dsimp only
  rw [t,a.homEquiv_naturality_left_symm,← assoc (x ⊗ₘ x),
    a.homEquiv_naturality_right_symm,comp_δ]
  simp only [F.map_comp,assoc]
  rw [← F.map_comp_assoc (μ i X X),Functor.Monoidal.μ_δ,F.map_id,id_comp,
    ← δ_natural_assoc,tensorHom_comp_tensorHom,← F.map_comp,Iso.inv_hom_id,
    F.map_id,tensorHom_id,id_whiskerRight,comp_id]
  rfl

theorem induced_mul (x y : (s.induced k).val) :
    letI := a.leftAdjointOplaxMonoidal
    s.inducedHom k a (x * y) =
      (T).map (λ_ _).inv ≫ δ (T).toFunctor (𝟙_ D) (𝟙_ D) ≫
        (s.inducedHom k a x ⊗ₘ s.inducedHom k a y) ≫ (λ_ _).hom := by
  let := a.leftAdjointOplaxMonoidal
  obtain ⟨f,rfl⟩ := (s.inducedHom k a).symm.surjective x
  obtain ⟨g,rfl⟩ := (s.inducedHom k a).symm.surjective y
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,entry_regular,entry_regular,
    entry_product,entry_value,← tensorHom_comp_tensorHom_assoc]
  let t := (s.kernel _).mpr (s.normal.trivial_left k a)
  let e : i.obj t.choose ≅ (P) := t.choose_spec.some
  exact (reassoc_of% coefficient_tensor k (i := i) a t.choose e) _

theorem induced_one :
    letI := a.leftAdjointOplaxMonoidal
    s.inducedHom k a 1 = η (T).toFunctor := by
  let := a.leftAdjointOplaxMonoidal
  rw [entry_one,entry_value,comp_ε,comp_η,a.homEquiv_naturality_right_symm,F.map_comp,assoc,
    ← F.map_comp_assoc (ε i),Functor.Monoidal.ε_η,F.map_id,id_comp]
  rfl

end TensorExactSequence
end CatLib