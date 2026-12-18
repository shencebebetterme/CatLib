/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:46:20 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.TrivialImage
public import CatLib.TensorCategory.ExactSequence.FiniteKernel

/-! # Characters of invertible objects and scalar adjoint actions -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false


attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable {D : C}


/-- Shimizu (3.18), using cancellation of the invertible object. -/
def character (d : IsTensorInvertible D) : A ⟶ 𝟙_ C :=
  let := d.isEquivalence_tensorRight
  (tensorRight D).preimage (adjointAction k a D ≫ (λ_ D).inv)

theorem character_spec (d : IsTensorInvertible D) :
    adjointAction k a D = character k a d ▷ D ≫ (λ_ D).hom := by
  let := d.isEquivalence_tensorRight
  change _ = (tensorRight D).map ((tensorRight D).preimage _) ≫ _
  rw [Functor.map_preimage,assoc,Iso.inv_hom_id,comp_id]

theorem character_ext (d : IsTensorInvertible D) {c : A ⟶ 𝟙_ C}
    (e : adjointAction k a D = c ▷ D ≫ (λ_ D).hom) : character k a d = c := by
  let := d.isEquivalence_tensorRight
  apply (tensorRight D).map_injective
  apply (cancel_mono (λ_ D).hom).mp
  exact (character_spec k a d).symm.trans e

@[reassoc] theorem action_natural {X Y : C} (f : X ⟶ Y) :
    A ◁ f ≫ adjointAction k a Y = adjointAction k a X ≫ f :=
  (transferFamily (I.obj (𝟙_ C)) ε₀).naturality f

theorem action_sum {T : C} (t : IsSumOfTensorUnits T) (d : IsTensorInvertible D) :
    adjointAction k a (T ⊗ D) = character k a d ▷ (T ⊗ D) ≫ (λ_ _).hom := by
  let c := character k a d
  have eq (f : D ⟶ T ⊗ D) :
      A ◁ f ≫ adjointAction k a (T ⊗ D) =
        A ◁ f ≫ c ▷ (T ⊗ D) ≫ (λ_ _).hom := by
    rw [action_natural, character_spec k a d, whisker_exchange_assoc, leftUnitor_naturality, assoc]
  obtain ⟨n,⟨e⟩⟩ := t
  let W := fun _ : Fin n => 𝟙_ C
  let p i := (λ_ D).inv ≫ (biproduct.ι W i ≫ e.inv) ▷ D
  let q i := (e.hom ≫ biproduct.π W i) ▷ D ≫ (λ_ D).hom
  have h : ∑ i, q i ≫ p i = 𝟙 (T ⊗ D) := by
    simp only [p,q,assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,← sum_whiskerRight,
      ← Preadditive.comp_sum]
    simp only [← assoc _ _ e.inv, ← Preadditive.sum_comp, biproduct.total]
    erw [comp_id,Iso.hom_inv_id, id_whiskerRight]
  have w : ∑ i, A ◁ (q i ≫ p i) = 𝟙 (A ⊗ T ⊗ D) := by
    rw [← whiskerLeft_sum, h, whiskerLeft_id]
  apply (cancel_epi (𝟙 (A ⊗ T ⊗ D))).mp
  rw [← w,Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [whiskerLeft_comp, assoc, eq, assoc]

theorem character_eq_counit [IsAlgClosed k] (d : IsTensorInvertible D) :
    character k a d = ε₀ ↔ Nonempty (D ≅ 𝟙_ C) := by
  let := RingCategory.simpleUnit (C := C) k
  let := d.simple
  constructor
  · intro h
    have tr := trivial_of_action k a ((character_spec k a d).trans (by rw [h]))
    by_contra ne
    apply id_nonzero D
    apply IsSumOfTensorUnits.ext tr
    intro p
    have z : p = 0 := by
      by_contra nz
      let := isIso_of_hom_simple nz
      exact ne ⟨(asIso p).symm⟩
    rw [z,zero_comp,zero_comp]
  · rintro ⟨e⟩
    apply character_ext k a d
    apply (cancel_mono e.hom).mp
    rw [← action_natural, adjointAction_one,assoc,← leftUnitor_naturality,
      ← whisker_exchange_assoc]
    congr 1
    monoidal

end CatLib.FusionCenter.Integrals
