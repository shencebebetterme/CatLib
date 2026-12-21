/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:50:03 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Functions

/-! # The universal family of maps parametrized by the dual of a trivial object -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open MonoidalPreadditive IsSumOfTensorUnits
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  {V X Y : D}

theorem resolve (t : IsSumOfTensorUnits V) :
    ∃ (n : ℕ) (v : Fin n → (𝟙_ D ⟶ V)) (p : Fin n → (V ⟶ 𝟙_ D)),
      (∑ j, p j ≫ v j) = 𝟙 V := by
  let : Module.Finite k (UnitHom.Small.space k V) := UnitHom.Small.finite k V
  let b := Module.finBasis k (UnitHom.Small.space k V)
  obtain ⟨v,p,d,_⟩ := TensorExactSequence.dual_vectors k t b
  exact ⟨_,v,p,d⟩

theorem separate (t : IsSumOfTensorUnits V) {f g : Y ⟶ V ⊗ X}
    (h : ∀ p : V ⟶ 𝟙_ D, f ≫ p ▷ X ≫ (λ_ _).hom = g ≫ p ▷ X ≫ (λ_ _).hom) : f = g := by
  obtain ⟨n,v,p,d⟩ := resolve t
  have e : ∀ j, f ≫ p j ▷ X = g ≫ p j ▷ X :=
    fun j => (cancel_mono (λ_ X).hom).mp (by rw [assoc,assoc,h])
  have a := congrArg (fun z => f ≫ z ▷ X) d
  have b := congrArg (fun z => g ≫ z ▷ X) d
  simp only [sum_whiskerRight,comp_whiskerRight,Preadditive.comp_sum,← assoc,e,
    id_whiskerRight,comp_id] at a b
  exact a.symm.trans b

theorem coregular (t : IsSumOfTensorUnits V) (b : (V ⟶ 𝟙_ D) →ₗ[k] (Y ⟶ X)) :
    ∃! f : Y ⟶ V ⊗ X, ∀ p : V ⟶ 𝟙_ D, f ≫ p ▷ X ≫ (λ_ _).hom = b p := by
  obtain ⟨n,v,p,d⟩ := resolve t
  let f := ∑ j, b (p j) ≫ (λ_ X).inv ≫ v j ▷ X
  have e (q : V ⟶ 𝟙_ D) : f ≫ q ▷ X ≫ (λ_ X).hom = b q := by
    have a : ∑ j, scalar k (v j ≫ q) • p j = q := by
      have h := congrArg (fun z => z ≫ q) d
      simp only [Preadditive.sum_comp,assoc,id_comp] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro j _
      conv_rhs => rw [← TensorExactSequence.scalar_smul k (v j ≫ q)]
      rw [Linear.comp_smul,comp_id]
    conv_rhs => rw [← a,map_sum]
    unfold f
    rw [Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [assoc,assoc,← comp_whiskerRight_assoc,← TensorExactSequence.scalar_smul k (v j ≫ q),
      MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,id_comp,
      Linear.comp_smul,Iso.inv_hom_id,Linear.comp_smul,comp_id,map_smul,TensorExactSequence.scalar_smul]
  exact ⟨f,e,fun g h => separate t fun p => (h p).trans (e p).symm⟩

end SchemeAction
end CatLib