/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:37:04 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coordinates

/-! # Products of matrix entries in unit coordinates -/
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

theorem scalar_id (D : Type*) [Category* D] [TensorCategory k D] :
    scalar k (𝟙 (𝟙_ D)) = 1 :=
  map_one (TensorCategory.unitEndEquiv (C := D) (k := k)).symm

theorem scalar_smul (f : 𝟙_ D ⟶ 𝟙_ D) : scalar k f • 𝟙 (𝟙_ D) = f :=
  congrArg End.asHom ((TensorCategory.unitEndEquiv (C := D) (k := k)).apply_symm_apply (End.of f))

theorem scalar_tensor (f g : 𝟙_ D ⟶ 𝟙_ D) :
    scalar k ((λ_ (𝟙_ D)).inv ≫ (f ⊗ₘ g) ≫ (λ_ _).hom) = scalar k f * scalar k g := by
  conv_lhs => rw [← scalar_smul k f,← scalar_smul k g]
  simp only [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight,whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,id_comp,Iso.inv_hom_id,
    map_smul,scalar_id,smul_eq_mul,mul_one]
  exact mul_comm _ _

theorem entry_product (X Y : B) (f : F.obj (i.obj X) ⟶ 𝟙_ D) (g : F.obj (i.obj Y) ⟶ 𝟙_ D)
    (x : 𝟙_ D ⟶ F.obj (i.obj X)) (y : 𝟙_ D ⟶ F.obj (i.obj Y)) :
    s.entry k X f x * s.entry k Y g y =
      s.entry k (X ⊗ Y) (δ (J) X Y ≫ (f ⊗ₘ g) ≫ (λ_ _).hom)
        ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ (J) X Y) := by
  let : (W).Monoidal := s.fiberMonoidal k
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  have t : tensorForm (W) X Y (functional k _ f) (functional k _ g) =
      functional k ((J).obj (X ⊗ Y)) (δ (J) X Y ≫ (f ⊗ₘ g) ≫ (λ_ _).hom) := by
    apply tensorVector_ext (W)
    intro u v
    obtain ⟨a,rfl⟩ := (coord k ((J).obj X)).surjective u
    obtain ⟨b,rfl⟩ := (coord k ((J).obj Y)).surjective v
    rw [tensorForm_apply]
    have e := fiber_tensor k (i := i) (F := F) X Y a b
    refine (congrArg₂ (· * ·) (functional_coord k ((J).obj X) f a)
      (functional_coord k ((J).obj Y) g b)).trans ?_
    let r := δ (J) X Y ≫ (f ⊗ₘ g) ≫ (λ_ _).hom
    refine Eq.symm ((congrArg (functional k ((J).obj (X ⊗ Y)) r) e).trans
      ((functional_coord k ((J).obj (X ⊗ Y)) r _).trans ?_))
    unfold r
    rw [assoc,assoc,Functor.Monoidal.μ_δ_assoc,tensorHom_comp_tensorHom_assoc,scalar_tensor]
  dsimp only [entry]
  rw [coeff_mul_coeff,t]
  exact congrArg (coeff (W) _ _) (fiber_tensor k (i := i) (F := F) X Y x y)

theorem entry_one :
    (1 : (s.induced k).val) = s.entry k (𝟙_ B) (η (J)) (ε (J)) := by
  let : (W).Monoidal := s.fiberMonoidal k
  let : HasCoend (bifunctor (W)) := (s.kernelPair k).toRingFiberPair.coendExists
  have h : (ε (W)).hom (1 : k) = coord k _ (ε (J)) := by
    change (functor k).map (ε (J)) (unitMap k 1) = _
    rw [unitMap_apply,one_smul,map_coord,id_comp]
  have t : (η (W)).hom = functional k _ (η (J)) := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (Functor.Monoidal.εIso (W)).toLinearEquiv.surjective x
    have hy : (ε (W)).hom y = y • coord k _ (ε (J)) := by
      let f : k →ₗ[k] (W).obj (𝟙_ B) := (ε (W)).hom
      rw [← h]
      exact (congrArg f (mul_one y).symm).trans (map_smul f y (1 : k))
    change (η (W)).hom ((ε (W)).hom y) = functional k _ (η (J)) ((ε (W)).hom y)
    conv_rhs => rw [hy,map_smul,functional_coord,Functor.Monoidal.ε_η,scalar_id,smul_eq_mul,mul_one]
    exact (Functor.Monoidal.εIso (W)).toLinearEquiv.symm_apply_apply _
  exact (one_eq_coeff (W)).trans (congrArg₂ (coeff (W) _) t h)

end TensorExactSequence
end CatLib