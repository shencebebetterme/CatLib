/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:48 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ExtendedFusion
public import CatLib.FusionCategory.Finiteness.MultifusionForm

/-! # Conjugating a split tensor form

Every field automorphism fixing the defining field gives a fully faithful
strong monoidal functor on the Hom-wise scalar extension. Its tensorator
is the original tensorator, independent of the automorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidedField
open CategoryTheory MonoidalCategory LinearTensorProduct
open Functor.Monoidal Functor.LaxMonoidal
open scoped TensorProduct ScalarExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [CharZero k]
    {K : IntermediateField ℚ k} {B C : Type (u+1)}
    [Category.{u} B] [Category.{u} C] [FusionCategory K B] [FusionCategory k C]
    {J : B ⥤ C} (h : IsScalarExtension K J) (σ : k ≃ₐ[K] k)

local notation "D" => ScalarExtension K k B

def twistHom (X Y : B) : (k ⊗[K] (X ⟶ Y)) ≃+ (J.obj X ⟶ J.obj Y) :=
  (TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl K (X ⟶ Y))).toAddEquiv.trans
    (h.hom X Y).choose.toAddEquiv

theorem twistHom_tmul {X Y : B} (a : k) (f : X ⟶ Y) :
    twistHom h σ X Y (a ⊗ₜ[K] f) = σ a • J.map f := by
  change (h.hom X Y).choose (σ a ⊗ₜ[K] f) = _
  rw [show σ a ⊗ₜ[K] f = σ a • (1 ⊗ₜ[K] f) by
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],map_smul,(h.hom X Y).choose_spec]

def conjugate : D ⥤ C where
  obj X := J.obj X.right
  map {X Y} f := twistHom h σ X.right Y.right f
  map_id X := by
    change twistHom h σ _ _ (1 ⊗ₜ[K] 𝟙 X.right) = _
    rw [twistHom_tmul,map_one,one_smul,J.map_id]
  map_comp {X Y Z} f g := by
    induction f using hom_induction with
    | add _ _ i j => rw [Preadditive.add_comp,map_add,map_add,Preadditive.add_comp,i,j]
    | tmul a b =>
      induction g using hom_induction with
      | add _ _ i j => rw [Preadditive.comp_add,map_add,map_add,Preadditive.comp_add,i,j]
      | tmul c d =>
        change k at a c
        change twistHom h σ _ _ (((c : k) * (a : k)) ⊗ₜ[K] (b ≫ d)) =
          twistHom h σ _ _ (a ⊗ₜ[K] b) ≫ twistHom h σ _ _ (c ⊗ₜ[K] d)
        rw [twistHom_tmul,twistHom_tmul,twistHom_tmul,map_mul,J.map_comp,
          Linear.comp_smul,Linear.smul_comp,mul_smul]

instance : (conjugate h σ).Full where
  map_surjective {X Y} := (twistHom h σ X.right Y.right).surjective

instance : (conjugate h σ).Faithful where
  map_injective {X Y} := (twistHom h σ X.right Y.right).injective

instance : (conjugate h σ).Additive where
  map_add {X Y} f g := map_add (twistHom h σ X.right Y.right) f g

theorem conjugate_map {X Y : D} (a : k) (f : X.right ⟶ Y.right) :
    (conjugate h σ).map (pure (X := X) (Y := Y) a f) = σ a • J.map f :=
  twistHom_tmul h σ a f

variable [J.Monoidal]

instance : (conjugate h σ).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := εIso J
  μIso := fun X Y => μIso J X.right Y.right
  μIso_hom_natural_left := fun {X Y} f Z => by
    induction f using hom_induction with
    | add _ _ i j => rw [Functor.map_add,MonoidalPreadditive.add_whiskerRight,
        Preadditive.add_comp,MonoidalPreadditive.add_whiskerRight,Functor.map_add,
        Preadditive.comp_add,i,j]
    | tmul a b =>
      change k at a
      change twistHom h σ _ _ (a ⊗ₜ[K] b) ▷ J.obj Z.right ≫ (μIso J _ _).hom =
        _ ≫ twistHom h σ _ _ (((a : k) * 1) ⊗ₜ[K] (b ⊗ₘ 𝟙 Z.right))
      rw [mul_one,tensorHom_id,twistHom_tmul,twistHom_tmul,MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp,Linear.comp_smul,μIso_hom,μIso_hom,μ_natural_left]
  μIso_hom_natural_right := fun {X Y} Z f => by
    induction f using hom_induction with
    | add _ _ i j => rw [Functor.map_add,MonoidalPreadditive.whiskerLeft_add,
        Preadditive.add_comp,MonoidalPreadditive.whiskerLeft_add,Functor.map_add,
        Preadditive.comp_add,i,j]
    | tmul a b =>
      change k at a
      change J.obj Z.right ◁ twistHom h σ _ _ (a ⊗ₜ[K] b) ≫ (μIso J _ _).hom =
        _ ≫ twistHom h σ _ _ ((1 * (a : k)) ⊗ₜ[K] (𝟙 Z.right ⊗ₘ b))
      rw [one_mul,id_tensorHom,twistHom_tmul,twistHom_tmul,MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp,Linear.comp_smul,μIso_hom,μIso_hom,μ_natural_right]
  associativity := fun X Y Z => by
    change _ ≫ _ ≫ twistHom h σ _ _ ((1 : k) ⊗ₜ[K] (α_ X.right Y.right Z.right).hom) = _
    rw [twistHom_tmul,map_one,one_smul]
    exact Functor.LaxMonoidal.associativity J X.right Y.right Z.right
  left_unitality := fun X => by
    change _ = _ ≫ _ ≫ twistHom h σ _ _ ((1 : k) ⊗ₜ[K] (λ_ X.right).hom)
    rw [twistHom_tmul,map_one,one_smul]
    exact Functor.LaxMonoidal.left_unitality J X.right
  right_unitality := fun X => by
    change _ = _ ≫ _ ≫ twistHom h σ _ _ ((1 : k) ⊗ₜ[K] (ρ_ X.right).hom)
    rw [twistHom_tmul,map_one,one_smul]
    exact Functor.LaxMonoidal.right_unitality J X.right }

end CatLib.Frobenius.BraidedField
