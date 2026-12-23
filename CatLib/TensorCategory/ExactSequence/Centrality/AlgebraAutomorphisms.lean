/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:50:45 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coalgebra
public import CatLib.TensorCategory.ExactSequence.Centrality.AlgebraCharacters
public import CatLib.HopfAlgebra.Functions.Characters
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Automorphisms of the induced algebra and the dual group -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory Category TensorFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)
local notation "U" => 𝟙_ D
local notation "A" => Mon.X (inducedUnitAlgebra b)
local notation "e" => b.counit.app (U)
local notation "J" => i ⋙ F


open IsSumOfTensorUnits WithConv
set_option maxHeartbeats 600000
local notation "B₀" => inducedUnitAlgebra b
local notation "χ" => s.endCharacters k a b

theorem character_entry (z : End (B₀)) (X : B) (f : F.obj (i.obj X) ⟶ U)
    (v : U ⟶ F.obj (i.obj X)) :
    χ z (s.entry k X f v) =
      scalar k (v ≫ F.map (b.homEquiv _ _ f) ≫ F.map z.asHom.hom ≫ e) := by
  change s.endDual k a b z.asHom.hom _ = _
  rw [endDual_apply,right_entry,assoc]

theorem character_comp (z w : End (B₀)) :
    toConv (χ (z*w)) = toConv (χ w) * toConv (χ z) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  obtain ⟨X,f,v,rfl⟩ := s.right_surjective k a x
  obtain ⟨n,u,p,r,d⟩ := s.entry_comul k X
  let l := F.map (b.homEquiv _ _ f) ≫ F.map w.asHom.hom ≫ e
  have fl : b.homEquiv _ _ l = b.homEquiv _ _ f ≫ w.asHom.hom := by
    apply (b.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = F.map (_ ≫ _) ≫ e
    rw [F.map_comp,assoc]
  have eq : χ (z*w) (s.entry k X f v) = χ z (s.entry k X l v) := by
    erw [character_entry,character_entry,fl,F.map_comp _ w.asHom.hom,assoc]
    change _ = scalar k (v ≫ F.map (b.homEquiv _ _ f) ≫ F.map w.asHom.hom ≫ F.map z.asHom.hom ≫ e)
    rw [← F.map_comp_assoc w.asHom.hom]
    rfl
  change χ (z*w) _ = (toConv (χ w) * toConv (χ z)) _
  rw [eq,FiniteFunctions.mul_apply,d,map_sum]
  let t : (F.obj (i.obj X) ⟶ U) →ₗ[k] (s.induced k).val :=
    (s.inducedHom k a).symm.toLinearMap.comp
      (Linear.leftComp k (U) (F.map ((a.homEquiv _ _).symm v)))
  have ev (y) : t y = s.entry k X y v := by
    apply (s.inducedHom k a).injective
    exact ((s.inducedHom k a).apply_symm_apply _).trans (s.entry_value k a X y v).symm
  have dec : l = ∑ j, scalar k (u j ≫ l) • p j := by
    conv_lhs => rw [← id_comp l,← r,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [assoc,← scalar_smul k (u j ≫ l),Linear.comp_smul,comp_id,scalar_smul]
  conv_lhs => rw [← ev,dec,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,ev,smul_eq_mul,FiniteDual.pair_tmul]
  change _ = χ w _ * χ z _
  rw [character_entry,character_entry]

end CatLib.TensorExactSequence

namespace CatLib.FiniteFunctions
open WithConv HopfAlgebra
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]

/-- Characters take values in a commutative field, so precomposition with
the antipode is multiplicative even for a noncommutative Hopf algebra. -/
@[instance_reducible] def characterGroup : Group (WithConv (H →ₐ[k] k)) where
  inv f := toConv (AlgHom.ofLinearMap (f.ofConv.toLinearMap.comp (antipode k))
    (by simp) (fun x y => by simp [antipode_mul_antidistrib,mul_comm]))
  inv_mul_cancel f := by
    apply WithConv.ext
    apply AlgHom.toLinearMap_injective
    have h := congrArg (f.ofConv.convPostcomp (C := H)) (LinearMap.antipode_mul_id (R := k))
    rw [map_mul,map_one] at h
    exact congrArg ofConv h

end CatLib.FiniteFunctions

namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory TensorFunctor WithConv
attribute [local instance] FiniteFunctions.characterGroup
universe u

variable (k : Type u) [Field k] {B : Type (u+1)} {C D : Type*}
    [Category.{u} B] [Category* C] [Category* D]
    [FiniteTensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

local notation "B₀" => inducedUnitAlgebra b
local notation "χ" => s.endCharacters k a b

/-- Inversion accounts for the opposite convention on categorical
endomorphisms. Every algebra endomorphism here is invertible. -/
def endGroup : End (B₀) ≃* WithConv ((s.induced k).val →ₐ[k] k) where
  toEquiv := ((χ).trans (WithConv.equiv _).symm).trans (Equiv.inv _)
  map_mul' z w := by
    change (toConv (χ (z*w)))⁻¹ = (toConv (χ z))⁻¹ * (toConv (χ w))⁻¹
    rw [character_comp,mul_inv_rev]

/-- The group in Lemma 5.12 is the group of characters of the coend. -/
def automorphismGroup : Aut (B₀) ≃* WithConv ((s.induced k).val →ₐ[k] k) :=
  (Aut.unitsEndEquivAut _).symm.trans ((Units.mapEquiv (s.endGroup k a b)).trans
    toUnits.symm)

end CatLib.TensorExactSequence
