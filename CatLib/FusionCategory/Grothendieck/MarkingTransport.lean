/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:53:59 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.MarkingInvariant

/-! # Changing the tensor model of a labeled realization

A tensor equivalence transports the permutation image of tensor
autoequivalences by conjugation. Thus the number of markings and the
obstruction to lifting all label permutations depend only on the tensor
category, even when its models live in different universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- Braidability can also be tested after replacing the underlying
tensor category, without choosing a braiding on either model. -/
theorem TensorCategory.IsTensorEquivalent.braidable_iff {k : Type*} [Semiring k]
    {C D : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (e : IsTensorEquivalent k C D) :
    Nonempty (BraidedCategory C) ↔ Nonempty (BraidedCategory D) := by
  constructor
  · rintro ⟨_⟩
    obtain ⟨F,m,_,eq⟩ := e.symm
    exact ⟨BraidedCategory.ofFullyFaithful F⟩
  · rintro ⟨_⟩
    obtain ⟨F,m,_,eq⟩ := e
    exact ⟨BraidedCategory.ofFullyFaithful F⟩

namespace FusionTable.Realization
universe u v u' v' u'' v'' w
variable {k : Type w} [Field k] [IsAlgClosed k] {n : ℕ} {t : FusionTable n}
  {unit dual} {h : t.Laws unit dual} {P : Realization.{u,v,w} k h}
  {Q : Realization.{u',v',w} k h} {R : Realization.{u'',v'',w} k h}
  {σ τ : t.automorphisms}

theorem Carries.symm (e : P.Carries Q σ) : Q.Carries P σ⁻¹ := by
  have w : (P.changeMarking (σ⁻¹ * σ)).identification.BasedEquivalent
      (Q.changeMarking σ⁻¹).identification :=
    (P.changeMarking σ).changeMarking_congr Q σ⁻¹ ((P.changeMarking_based_iff Q σ).mpr e)
  rw [inv_mul_cancel] at w
  exact (Q.changeMarking_based_iff P σ⁻¹).mp w.symm

theorem Carries.trans (e : P.Carries Q σ) (f : Q.Carries R τ) :
    P.Carries R (τ * σ) :=
  (P.changeMarking_based_iff R _).mp
    (((P.changeMarking σ).changeMarking_congr Q τ ((P.changeMarking_based_iff Q σ).mpr e)).trans
      ((Q.changeMarking_based_iff R τ).mpr f))

/-- Transport the liftable permutations by the actual change of labels. -/
theorem Carries.labelHom_range (e : P.Carries Q σ) :
    P.labelHom.range = Q.labelHom.range.comap (MulAut.conj σ).toMonoidHom := by
  ext τ
  rw [Subgroup.mem_comap,P.labelHom_range,Q.labelHom_range,mem_stabilizer_iff,mem_stabilizer_iff]
  change P.Carries P τ ↔ Q.Carries Q (σ * τ * σ⁻¹)
  refine ⟨fun a => e.symm.trans (a.trans e),fun a => ?_⟩
  simpa [mul_assoc] using (e.trans a).trans e.symm

variable (P Q)

/-- Fiber cardinality is intrinsic to the tensor category. -/
theorem card_fiber_eq_of_tensor (e : IsTensorEquivalent k P.C Q.C) :
    Nat.card {x // forgetMarking k h x = Quotient.mk (tensorSetoid k h) P} =
    Nat.card {x // forgetMarking k h x = Quotient.mk (tensorSetoid k h) Q} := by
  obtain ⟨σ,a⟩ := (P.tensor_iff_exists_carries Q).mp e
  rw [P.card_fiber_eq_labelHom_index,Q.card_fiber_eq_labelHom_index,a.labelHom_range]
  exact Q.labelHom.range.index_comap_of_surjective (MulAut.conj σ).surjective

theorem labelHom_surjective_iff_of_tensor (e : IsTensorEquivalent k P.C Q.C) :
    Function.Surjective P.labelHom ↔ Function.Surjective Q.labelHom := by
  rw [P.labelHom_surjective_iff_card_fiber,Q.labelHom_surjective_iff_card_fiber,
    P.card_fiber_eq_of_tensor Q e]

end FusionTable.Realization
end CatLib
