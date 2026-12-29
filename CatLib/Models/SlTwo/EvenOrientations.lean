/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:10 +08:00
-/
module

public import CatLib.Models.SlTwo.EvenClasses
public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence
public import CatLib.FusionCategory.Grothendieck.RealizationChoices

/-! # Orientations of the odd-level even part

The loop of a self-pairing is intrinsic to the tensor category. Its two
reciprocal parameters specify actual braidings. The comparison on even
tensor powers tests the original tensorator, in particular the identity
tensorator on a fixed category.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory BraidedCategory Tadpole ArtinBraid.Kauffman
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Tadpole.Alcove
variable {r : ℕ} {C : Type*} [Category.{0} C] [FusionCategory ℂ C]
    (A : Alcove ℂ r C) (hr : 0 < r)

/-- Regard the oriented bracket parameter as a function of the actual braiding. -/
def orientation (b : BraidedCategory C) : ℂ := letI := b; A.braidParameter hr

theorem orientation_spec (b : BraidedCategory C) :
    IsPrimitiveRoot (A.orientation hr b) (2*r+3) ∧
      A.loop = -A.orientation hr b - (A.orientation hr b)⁻¹ := by
  let := b
  exact ⟨A.braidParameter_primitive hr, A.loop_parameter hr⟩

theorem orientation_reverse (b : BraidedCategory C) :
    A.orientation hr (@reverseBraiding C _ _ b) = (A.orientation hr b)⁻¹ := by
  let := b
  let := A.pairing
  let t := A.coefficient hr
  have w := braiding_inv (A.coefficient_ne_zero hr) (A.bracket_loop hr) (A.bracket hr)
  let := reverseBraiding C
  have p := A.coefficient_unique hr (a := t⁻¹) (by rw [inv_inv]; exact w)
  exact (congrArg (· ^ 2) p).trans (inv_pow t 2)

theorem orientation_injective : Function.Injective (A.orientation hr) := by
  intro b c p
  have t := @Alcove.preserves r ℂ _ _ C _ _ b A hr C _ _ c A (𝟭 C) _ _ _ (Iso.refl _) p
  let := c
  exact ((BraidingTransport.along_eq_iff (CategoryTheory.Equivalence.refl (C := C)) b c).mpr t).symm.trans
    (pullBraiding_of_braided (𝟭 C))

end Tadpole.Alcove

open FusionTable SU2
variable {ℓ : ℕ} {C D : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* D] [FusionCategory ℂ D] (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (h : categoryTable ℂ e = evenTable ℓ)

/-- The squared bracket parameter in arbitrary universes. Its value can be
read in any model by `evenOrientation_model`. -/
def evenOrientation (b : BraidedCategory C) : ℂ :=
  letI := b
  evenBraidParameter odd pos
    (evenModel ℓ (even_braided_model odd pos e h).choose).toBraidedRealization

theorem evenOrientation_primitive (b : BraidedCategory C) :
    IsPrimitiveRoot (evenOrientation odd pos e h b) (ℓ+2) := by
  let := b
  exact evenBraidParameter_primitive odd pos
    (evenModel ℓ (even_braided_model odd pos e h).choose).toBraidedRealization

theorem evenOrientation_model [b : BraidedCategory C]
    (P : BraidedRealization.{1,0,0} ℂ (evenTable_laws ℓ)) :
    TensorCategory.IsBraidedEquivalent ℂ C P.C ↔
      evenOrientation odd pos e h b = evenBraidParameter odd pos P := by
  let Q := (evenModel ℓ (even_braided_model odd pos e h).choose).toBraidedRealization
  have t : TensorCategory.IsBraidedEquivalent ℂ C Q.C := (even_braided_model odd pos e h).choose_spec
  exact Iff.trans ⟨fun u => t.symm.trans u, fun u => t.trans u⟩
    (even_braided_iff odd pos Q.labels P.labels Q.table_eq P.table_eq)

theorem evenOrientation_iff (f : Fin (ℓ/2+1) ≃ SimpleClass D)
    (g : categoryTable ℂ f = evenTable ℓ) [b : BraidedCategory C] [d : BraidedCategory D] :
    TensorCategory.IsBraidedEquivalent ℂ C D ↔
      evenOrientation odd pos e h b = evenOrientation odd pos f g d := by
  let P := (evenModel ℓ (even_braided_model odd pos f g).choose).toBraidedRealization
  have t : TensorCategory.IsBraidedEquivalent ℂ D P.C := (even_braided_model odd pos f g).choose_spec
  exact Iff.trans ⟨fun u => u.trans t, fun u => u.trans t.symm⟩ (evenOrientation_model odd pos e h P)

theorem evenOrientation_forget_iff (f : Fin (ℓ/2+1) ≃ SimpleClass D)
    (g : categoryTable ℂ f = evenTable ℓ) [b : BraidedCategory C] [d : BraidedCategory D] :
    TensorCategory.IsTensorEquivalent ℂ C D ↔
      evenOrientation odd pos e h b = evenOrientation odd pos f g d ∨
      evenOrientation odd pos e h b = (evenOrientation odd pos f g d)⁻¹ := by
  let P := (evenModel ℓ (even_braided_model odd pos e h).choose).toBraidedRealization
  let Q := (evenModel ℓ (even_braided_model odd pos f g).choose).toBraidedRealization
  have p : TensorCategory.IsTensorEquivalent ℂ C P.C :=
    (even_braided_model odd pos e h).choose_spec.isTensorEquivalent
  have q : TensorCategory.IsTensorEquivalent ℂ D Q.C :=
    (even_braided_model odd pos f g).choose_spec.isTensorEquivalent
  exact Iff.trans ⟨fun u => p.symm.trans (u.trans q), fun u => p.trans (u.trans q.symm)⟩
    (even_forget_iff odd pos P Q)

/-- Compute the parameter after transport along a chosen tensor equivalence. -/
theorem evenOrientation_pull (P : Realization.{1,0,0} ℂ (evenTable_laws ℓ))
    (E : C ≌ P.C) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear ℂ]
    (d : BraidedCategory P.C) :
    evenOrientation odd pos e h (BraidingTransport.along E d) =
      (Alcove.ofTable odd P.labels P.table_eq).orientation (by omega) d := by
  let := d
  let := BraidingTransport.along E d
  exact (evenOrientation_model odd pos e h (P.withBraiding d)).mp
    ((TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C P.C).mpr ⟨BraidingTransport.linear ℂ E d⟩)

theorem evenOrientation_injective : Function.Injective (evenOrientation odd pos e h) := by
  obtain ⟨σ,t⟩ := even_tensor_model odd pos e h
  let P := (evenModel ℓ σ).toRealization
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C P.C).mp t
  intro b c
  obtain ⟨u,rfl⟩ := (BraidingTransport.along E).surjective b
  obtain ⟨v,rfl⟩ := (BraidingTransport.along E).surjective c
  rw [evenOrientation_pull odd pos e h P E, evenOrientation_pull odd pos e h P E]
  exact fun p => congrArg (BraidingTransport.along E)
    ((Alcove.ofTable odd P.labels P.table_eq).orientation_injective (by omega) p)

theorem evenOrientation_reverse (b : BraidedCategory C) :
    evenOrientation odd pos e h (@reverseBraiding C _ _ b) = (evenOrientation odd pos e h b)⁻¹ := by
  obtain ⟨σ,t⟩ := even_tensor_model odd pos e h
  let P := (evenModel ℓ σ).toRealization
  obtain ⟨E,m,a,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C P.C).mp t
  obtain ⟨d,rfl⟩ := (BraidingTransport.along E).surjective b
  rw [← BraidingTransport.along_reverseBraiding, evenOrientation_pull odd pos e h P E,
    evenOrientation_pull odd pos e h P E]
  exact (Alcove.ofTable odd P.labels P.table_eq).orientation_reverse _ _

end CatLib.SlTwo
