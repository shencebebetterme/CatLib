/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:41:05 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coalgebra

/-! # The group law in the regular coordinates of a normal tensor functor -/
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

theorem induced_counit (x : (s.induced k).val) :
    Coalgebra.counit (R := k) x = scalar k (a.unit.app (𝟙_ D) ≫ s.inducedHom k a x) := by
  obtain ⟨f,rfl⟩ := (s.inducedHom k a).symm.surjective x
  rw [LinearEquiv.apply_symm_apply,entry_regular,entry_counit,a.homEquiv_unit,assoc,
    ← F.map_comp_assoc,Iso.inv_hom_id,F.map_id,id_comp]

/-- The function on a product of two group elements is dual to composition
of the two regular actions. A single finite resolution works for every input. -/
theorem induced_comul :
    ∃ (n : ℕ) (u : Fin n → (𝟙_ D ⟶ F.obj (L.obj (𝟙_ D))))
      (p : Fin n → (F.obj (L.obj (𝟙_ D)) ⟶ 𝟙_ D)),
      (∑ j, p j ≫ u j) = 𝟙 _ ∧ ∀ x : (s.induced k).val,
        Coalgebra.comul (R := k) x =
        ∑ j, (s.inducedHom k a).symm
          ((T).map (u j) ≫ (T).μ.app (𝟙_ D) ≫ s.inducedHom k a x) ⊗ₜ[k]
          (s.inducedHom k a).symm (p j) := by
  let t := (s.kernel _).mpr (s.normal.trivial_left k a)
  let X := t.choose
  let e : i.obj X ≅ (P) := t.choose_spec.some
  obtain ⟨n,u,p,r,d⟩ := s.entry_comul k X
  refine ⟨n,fun j => u j ≫ F.map e.hom,fun j => F.map e.inv ≫ p j,?_,?_⟩
  · have z := congrArg (fun g => F.map e.inv ≫ g ≫ F.map e.hom) r
    simp only [Preadditive.sum_comp,Preadditive.comp_sum,assoc,id_comp,← F.map_comp,
      Iso.inv_hom_id,F.map_id] at z
    simpa only [assoc] using z
  · intro x
    obtain ⟨f,rfl⟩ := (s.inducedHom k a).symm.surjective x
    rw [LinearEquiv.apply_symm_apply,entry_regular]
    refine (d (F.map e.hom ≫ f) (a.homEquiv _ _ e.inv)).trans (Finset.sum_congr rfl ?_)
    intro j _
    apply congrArg₂ (fun z w : (s.induced k).val => z ⊗ₜ[k] w)
    · apply (s.inducedHom k a).injective
      rw [entry_value,LinearEquiv.apply_symm_apply,← F.map_comp_assoc,
        ← a.homEquiv_naturality_right_symm,a.homEquiv_counit,F.map_comp,assoc]
      rfl
    · apply (s.inducedHom k a).injective
      rw [entry_value,LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply]

end TensorExactSequence
end CatLib