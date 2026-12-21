/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:00:21 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.IntegralCharacter
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Existence and uniqueness of the modular function

Left multiplication acts on the integral object. When that object is
invertible this action comes from a unique algebra homomorphism to the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory MonoidalCategory Category Limits RightModules
open scoped MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A : Mon C} {e : A ⟶ Mon.trivial C}

variable {I : C} (d : Integral e I)

theorem Integral.left_invariant : Invariant e (A.X ◁ d.ι ≫ μ[A.X]) := by
  rw [Invariant,comp_whiskerRight,assoc,MonObj.mul_assoc,
    associator_naturality_middle_assoc,← whiskerLeft_comp_assoc,d.invariant]
  simp only [whiskerLeft_comp,assoc]
  erw [← associator_naturality_right_assoc]
  monoidal

theorem Integral.scalar_exists (h : IsTensorInvertible I) :
    ∃ a : A.X ⟶ 𝟙_ C, A.X ◁ d.ι ≫ μ[A.X] = a ▷ I ≫ (λ_ I).hom ≫ d.ι := by
  obtain ⟨f,hf⟩ := d.lift _ d.left_invariant
  let := h.isEquivalence_tensorRight
  obtain ⟨a,ha⟩ := (tensorRight I).map_surjective
    (show (tensorRight I).obj A.X ⟶ (tensorRight I).obj (𝟙_ C) from f ≫ (λ_ I).inv)
  change a ▷ I = _ at ha
  exact ⟨a,by rw [ha,assoc,Iso.inv_hom_id_assoc,hf]⟩

theorem Integral.one (h : IsTensorInvertible I) {a : A.X ⟶ 𝟙_ C}
    (w : A.X ◁ d.ι ≫ μ[A.X] = a ▷ I ≫ (λ_ I).hom ≫ d.ι) :
    η[A.X] ≫ a = 𝟙 (𝟙_ C) := by
  let := h.isEquivalence_tensorRight
  apply (tensorRight I).map_injective
  apply (cancel_mono ((λ_ I).hom ≫ d.ι)).mp
  change (η[A.X] ≫ a) ▷ I ≫ _ = 𝟙 (𝟙_ C) ▷ I ≫ _
  rw [comp_whiskerRight,assoc,← w,← whisker_exchange_assoc,MonObj.one_mul]
  monoidal

theorem Integral.mul (h : IsTensorInvertible I) {a : A.X ⟶ 𝟙_ C}
    (w : A.X ◁ d.ι ≫ μ[A.X] = a ▷ I ≫ (λ_ I).hom ≫ d.ι) :
    μ[A.X] ≫ a = (a ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom := by
  let := h.isEquivalence_tensorRight
  apply (tensorRight I).map_injective
  apply (cancel_mono ((λ_ I).hom ≫ d.ι)).mp
  change (μ[A.X] ≫ a) ▷ I ≫ _ = ((a ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom) ▷ I ≫ _
  rw [comp_whiskerRight,assoc,← w,← whisker_exchange_assoc,MonObj.mul_assoc,
    associator_naturality_right_assoc,← whiskerLeft_comp_assoc,w,whiskerLeft_comp,
    whiskerLeft_comp,assoc,assoc,w,tensorHom_def']
  monoidal

theorem Integral.character (h : IsTensorInvertible I) :
    ∃! χ : A ⟶ Mon.trivial C, d.Character χ := by
  obtain ⟨a,ha⟩ := d.scalar_exists h
  let χ : A ⟶ Mon.trivial C := Mon.Hom.mk' a (d.one h ha) (d.mul h ha)
  refine ⟨χ,ha,fun ψ hψ => ?_⟩
  let := h.isEquivalence_tensorRight
  apply Mon.Hom.ext
  apply (tensorRight I).map_injective
  apply (cancel_mono ((λ_ I).hom ≫ d.ι)).mp
  exact hψ.symm.trans ha

section Finite

open Radford
variable {k : Type*} [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    {B : Mon V} {b : B ⟶ Mon.trivial V} {J : V} (u : Integral b J)
    {M : RightModules B.X} (p : ProjectiveNakayama.Pair k (trivial b) M)

include u p in
theorem Integral.invertible (h : IsTensorInvertible M.A) : IsTensorInvertible J := by
  obtain ⟨j,_⟩ := u.underlying p
  obtain ⟨X,⟨v⟩,⟨w⟩⟩ := modular_invertible k V
  have hx : IsTensorInvertible X := ⟨modular k V,⟨w⟩,⟨v⟩⟩
  let t : X ⊗ M.A ≅ (Jᘁ : V) :=
    whiskerLeftIso X j ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso w _ ≪≫ λ_ _
  obtain ⟨_,_⟩ := ((hx.tensor h).of_iso t).pairing_isIso_of_second J
  exact isTensorInvertible_of_pairing J (Jᘁ : V)

end Finite
end CatLib.Augmented
