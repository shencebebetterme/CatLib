/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:06 +08:00
-/
module

public import CatLib.RepresentationTheory.OrientedBrauer.CasimirScalar
public import CatLib.RepresentationTheory.OrientedBrauer.ContractionSum
public import CatLib.RepresentationTheory.OrientedBrauer.CrossSpectrum
public import CatLib.RepresentationTheory.OrientedBrauer.ShorterRows

/-! # Nondegeneracy on invariant tensors outside the integer parameters

A vector invisible to every cap remains invisible after contraction.
Induction makes every contraction zero. Thus the exchange part of the
Casimir has eigenvalue the symmetry sign (zero for the general linear
group) minus the parameter. This is impossible by Jucys–Murphy integrality.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrientedBrauer
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

variable {k : Type} [Field k] {t : k} {σ : Option k}
local notation "w" => word t σ

variable [CharZero k] [IsAlgClosed k]

private theorem contracted_zero (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k))
    {x : Bool} {l : List Bool} (c : Canonical σ (x :: l))
    (f : 𝟙_ (Word t σ) ⟶ w (x :: l))
    (short : ∀ m : List Bool, m.length < l.length+1 → ∀ g : w (x :: l) ⟶ w m, f ≫ g = 0) :
    f = 0 := by
  by_contra ne
  have e := casimir_scalar c f
  rw [casimir_split,Preadditive.comp_sub,join_zero f short,sub_zero] at e
  obtain ⟨a,ha⟩ := cross_eigenvalue x l _ f ne e
  have sign : ∃ b : ℤ, (b:k) = σ.getD 0 := by
    rcases s with rfl | rfl | rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  obtain ⟨b,hb⟩ := sign
  exact ht (b - a) (by rw [Int.cast_sub,hb,ha,sub_sub_cancel])

theorem invariant_pairing (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k))
    {l : List Bool} (c : Canonical σ l) (f : 𝟙_ (Word t σ) ⟶ w l)
    (h : ∀ g : w l ⟶ 𝟙_ _, f ≫ g = 0) : f = 0 := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    cases l with
    | nil => exact (Category.comp_id f).symm.trans (h (𝟙 _))
    | cons x l =>
      apply contracted_zero s ht c
      intro m lt g
      let e := rowIso (w m)
      apply (cancel_mono e.hom).mp
      rw [zero_comp]
      refine ih _ ?_ (canonical_prepend σ (w m).boundary (l := []) (by simp [Canonical])) _ ?_
      · change (prepend σ (w m).boundary []).length < (x :: l).length
        rw [length_normalized,List.length_cons]
        exact lt
      · intro a
        rw [Category.assoc,Category.assoc,h]

theorem invariant_pairing_word (s : Standard σ) (ht : ∀ n : ℤ, t ≠ (n:k))
    {Y : Word t σ} (f : 𝟙_ (Word t σ) ⟶ Y)
    (h : ∀ g : Y ⟶ 𝟙_ _, f ≫ g = 0) : f = 0 := by
  apply (cancel_mono (rowIso Y).hom).mp
  rw [zero_comp]
  exact invariant_pairing s ht (canonical_prepend σ _ (l := []) (by simp [Canonical]))
    _ fun g => by rw [Category.assoc,h]

end CatLib.OrientedBrauer
