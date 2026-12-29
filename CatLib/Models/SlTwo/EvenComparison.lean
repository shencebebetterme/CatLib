/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:47:41 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleBraiding
public import CatLib.Models.SlTwo.EvenRule
public import CatLib.FusionCategory.Dimension.GaloisRibbon
public import CatLib.TensorCategory.Ribbon.UniquePivot
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Equivalence tests for realizations of the odd-level even rule

Simple labels are intrinsic. Thus the tadpole invariants detect ordinary
linear equivalence with tensor, braided, or ribbon structure, with no
compatibility assumption on the numberings.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory BraidedCategory Tadpole ArtinBraid.Kauffman
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Tadpole.Alcove
variable {r : ℕ} {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] [BraidedCategory C]
    (A : Alcove k r C) (hr : 0 < r)

include hr in
theorem coefficient_unique [ExactPairing A.gen A.gen] {a : k}
    (h : (β_ A.gen A.gen).hom = a • 𝟙 _ + a⁻¹ • (ε_ A.gen A.gen ≫ η_ A.gen A.gen)) :
    A.coefficient hr = a := by
  exact (preservesCrossing_iff (X := A.gen) (Y := A.gen) (𝟭 C) (Iso.refl A.gen) (A.bracket hr) h A.loop_eq
    (A.loop_sq hr)).mp (Functor.LaxBraided.braided (F := 𝟭 C) _ _)

def conjugateScalars (σ : k ≃+* k) :
    letI := FusionCategory.conjugate (C := C) σ
    Alcove k r C := by
  let V := A.label
  have z := A.zero
  have e (i j : Fin (r+1)) :=
    (conjugate_fusionMultiplicity σ (V i).rep (V (Fin.last r)).rep (V j).rep).trans (A.rule i j)
  let := FusionCategory.conjugate (C := C) σ
  exact ⟨V,z,e⟩

theorem conjugate_parameter (σ : k ≃+* k) :
    let p := A.braidParameter hr
    let T := A.conjugateScalars σ
    letI := FusionCategory.conjugate (C := C) σ
    T.braidParameter hr = σ p := by
  let q := A.pairing
  let := q
  have b := conjugate_bracket σ (A.bracket hr)
  let T := A.conjugateScalars σ
  let := FusionCategory.conjugate (C := C) σ
  let : ExactPairing T.gen T.gen := q
  have e := T.coefficient_unique hr b
  exact (congrArg (· ^ 2) e).trans (map_pow σ _ 2).symm

end Tadpole.Alcove

variable {ℓ : ℕ} {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ)
    (e : Fin (ℓ/2+1) ≃ SimpleClass C) (f : Fin (ℓ/2+1) ≃ SimpleClass D)
    (h : categoryTable ℂ e = evenTable ℓ) (g : categoryTable ℂ f = evenTable ℓ)

/-- The loop is a complete invariant of the unlabelled tensor category. -/
theorem even_tensor_iff :
    TensorCategory.IsTensorEquivalent ℂ C D ↔
      (Alcove.ofTable odd e h).loop = (Alcove.ofTable odd f g).loop := by
  rw [TensorCategory.isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,a,l⟩
    exact (Alcove.ofTable odd e h).loop_map (Alcove.ofTable odd f g) E.functor
      (even_label_iso odd e f h g E (Fin.last _)).some
  · intro p
    obtain ⟨E,l,⟨m⟩,_⟩ := (Alcove.ofTable odd e h).tensor (Alcove.ofTable odd f g) p
    exact ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

variable [BraidedCategory C] [BraidedCategory D]

theorem even_parameter_primitive :
    IsPrimitiveRoot ((Alcove.ofTable odd e h).braidParameter (by omega)) (ℓ+2) := by
  rw [show ℓ+2 = 2*(ℓ/2)+3 by omega]
  exact (Alcove.ofTable odd e h).braidParameter_primitive _

/-- No ribbon structure is assumed on either of the braided categories. -/
theorem even_braided_iff :
    TensorCategory.IsBraidedEquivalent ℂ C D ↔
      (Alcove.ofTable odd e h).braidParameter (by omega) =
      (Alcove.ofTable odd f g).braidParameter (by omega) := by
  constructor
  · intro a
    obtain ⟨E,b,a,l⟩ := (TensorCategory.isBraidedEquivalent_iff ℂ C D).mp a
    exact (Alcove.ofTable odd e h).parameter_map _ (Alcove.ofTable odd f g) E.functor
      (even_label_iso odd e f h g E (Fin.last _)).some
  · intro p
    obtain ⟨E,_⟩ := (Alcove.ofTable odd e h).braided_of_parameter _ (Alcove.ofTable odd f g) p
    exact (TensorCategory.isBraidedEquivalent_iff_nonempty ℂ C D).mpr ⟨E⟩

theorem even_ribbon_iff (r : RibbonStructure C) (s : RibbonStructure D) :
    TensorCategory.IsRibbonEquivalent ℂ r.θ s.θ ↔
      (Alcove.ofTable odd e h).braidParameter (by omega) =
      (Alcove.ofTable odd f g).braidParameter (by omega) := by
  let := even_unique_pivot odd e h
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (even_braided_iff odd pos e f h g)

end CatLib.SlTwo
