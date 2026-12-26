/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Fusion
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.FusionCategory.ModularExtension.Sixteen.Classification
public import CatLib.TensorCategory.Tannaka.ParityCenter
public import CatLib.Models.SuperVectorSpaces.Fusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # The braiding invariant of the Drinfeld centre of super vector spaces -/

namespace CatLib.TensorCategory

namespace Sixteen

open CategoryTheory MonoidalCategory

/-- The central unit with the parity crossing. -/
noncomputable def parityCenter : Center (SVec ℂ) := ⟨𝟙_ (SVec ℂ), (SVec.parity ℂ).halfBraiding⟩

/-- The unit object of `sVec` with the parity half-braiding is a simple object of the Drinfeld
centre of `sVec`: its endomorphisms are those of the unit object of `sVec`, the scalars, and
the centre is a fusion category. -/
theorem simple_mk_parityHalfBraiding :
    Simple parityCenter := by
  have hZ : AdmitsFusion ℂ (Center (SVec ℂ)) := Center.isFusion_of_isFusion_of_charZero ℂ
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ (SVec ℂ)))) := AdmitsTensor.unit_scalars
  set e := parityCenter with he
  have hspan : ∀ f : e ⟶ e, ∃ c : ℂ, c • 𝟙 e = f := by
    intro f
    obtain ⟨c, hc⟩ := hunit.2 (End.of ((Center.forget (SVec ℂ)).map f))
    refine ⟨c, (Center.forget _).map_injective ?_⟩
    rw [Center.forget_map_smul]
    rw [Algebra.algebraMap_eq_smul_one] at hc
    exact congrArg End.asHom hc
  have hne : 𝟙 e ≠ 0 := by
    intro h0
    have h1 : (Center.forget (SVec ℂ)).map (𝟙 e) = 0 := by
      rw [h0]
      rfl
    have h2 : algebraMap ℂ (End (𝟙_ (SVec ℂ))) 1 = algebraMap ℂ (End (𝟙_ (SVec ℂ))) 0 := by
      rw [map_one, map_zero]
      exact End.ext h1
    exact one_ne_zero (hunit.1 h2)
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := (Center (SVec ℂ)))
  exact simple_of_finrank_end_eq_one ℂ e (finrank_eq_one (𝟙 e) hne hspan)

/-- The unit object of `sVec` with the parity half-braiding is odd for the canonical embedding
of `sVec` into its Drinfeld centre: its double braiding with the image of the fermion is `-1`,
because the parity involution of the fermion is `-1`. -/
theorem isOdd_mk_parityHalfBraiding :
    IsOdd (Center.ofBraided (SVec ℂ))
      parityCenter := by
  apply (Center.forget _).map_injective
  change (β_ (SVec.oddLine ℂ) (𝟙_ (SVec ℂ))).hom ≫
      (λ_ (SVec.oddLine ℂ)).hom ≫ (SVec.parity ℂ).app (SVec.oddLine ℂ) ≫ (ρ_ (SVec.oddLine ℂ)).inv =
    -𝟙 ((SVec.oddLine ℂ) ⊗ 𝟙_ (SVec ℂ))
  rw [SVec.parity_oddLine, Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg,
    Category.id_comp, braiding_leftUnitor_assoc, Iso.hom_inv_id]

/-- **The braiding invariant of the Drinfeld centre of `sVec` is `1`.**  For the canonical
embedding `ι₀` of `sVec` into its Drinfeld centre, the unit object of `sVec` with the parity
half-braiding is an odd simple object whose braiding with itself is the identity. -/
theorem isInvariant_ofBraided_sVec : IsInvariant (Center.ofBraided (SVec ℂ)) 1 := by
  refine Or.inl ⟨parityCenter,
    simple_mk_parityHalfBraiding, isOdd_mk_parityHalfBraiding, ?_⟩
  rw [one_smul]
  apply (Center.forget _).map_injective
  change (λ_ (𝟙_ (SVec ℂ))).hom ≫ (SVec.parity ℂ).app (𝟙_ (SVec ℂ)) ≫ (ρ_ (𝟙_ (SVec ℂ))).inv =
    𝟙 (𝟙_ (SVec ℂ) ⊗ 𝟙_ (SVec ℂ))
  rw [SVec.parity_unit, Category.id_comp, unitors_equal, Iso.hom_inv_id]

/-- The braiding invariant of the Drinfeld centre of `sVec` is `1` for every additive and
linear structure of the centre that is inherited from `sVec`: there is only one. -/
theorem isInvariant_ofBraided_sVec_of_isInherited [P : Preadditive (Center (SVec ℂ))]
    [L : Linear ℂ (Center (SVec ℂ))] (h : Center.IsInherited ℂ (SVec ℂ)) :
    IsInvariant (Center.ofBraided (SVec ℂ)) 1 := by
  obtain rfl := h.preadditive_eq
  obtain rfl := h.linear_eq
  exact isInvariant_ofBraided_sVec

/-- The canonical embedding `ι₀` of `sVec` into its Drinfeld centre is a minimal extension of
`sVec`.  The centre of a fusion category is a fusion category with trivial Müger centre, `ι₀`
is linear, full and faithful, and, `sVec` being symmetric, an object of the centre centralizes
the image of `ι₀` exactly when its half-braiding is the braiding of `sVec`, that is, when it
lies in the image. -/
theorem isMinimalExtension_ofBraided_sVec :
    IsMinimalExtension (Center.ofBraided (SVec ℂ)) := by
  have hZ : AdmitsFusion ℂ (Center (SVec ℂ)) := Center.isFusion_of_isFusion_of_charZero ℂ
  have hZ' : HasTrivialMugerCenter (Center (SVec ℂ)) := by
    obtain ⟨R⟩ := AdmitsMultitensor.hasDuals (k := ℂ) (C := (SVec ℂ))
    exact Center.hasTrivialMugerCenter_of_isFusion ℂ inferInstance
  have hmap : (mugerCenter (SVec ℂ)).map (Center.ofBraided (SVec ℂ)) =
      (Center.ofBraided (SVec ℂ)).essImage := by
    ext Y
    constructor
    · rintro ⟨X, -, ⟨i⟩⟩
      exact ⟨X, ⟨i⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, mugerCenter_iff.2 fun Z => SymmetricCategory.symmetry X Z, ⟨i⟩⟩
  refine
    { isFusion := hZ
      hasTrivialMugerCenter := hZ'
      additive := Center.additive_ofBraided
      linear := Center.linear_ofBraided ℂ
      full := Center.full_ofBraided
      faithful := Center.faithful_ofBraided
      centralizer_map_mugerCenter := ?_ }
  rw [hmap]
  ext Y
  rw [Center.centralizer_essImage_ofBraided_iff]
  constructor
  · intro h
    have comm : ∀ U : (SVec ℂ), 𝟙 ((Center.forget (SVec ℂ)).obj Y) ▷ U ≫
        (Y.2.β U).hom =
          (((Center.ofBraided (SVec ℂ)).obj
            ((Center.forget (SVec ℂ)).obj Y)).2.β U).hom ≫
            U ◁ 𝟙 ((Center.forget (SVec ℂ)).obj Y) := by
      intro U
      change _ = (β_ _ U).hom ≫ U ◁ 𝟙 _
      rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        h U, SymmetricCategory.braiding_swap_eq_inv_braiding]
    let g : (Center.ofBraided (SVec ℂ)).obj ((Center.forget (SVec ℂ)).obj Y) ⟶ Y :=
      Center.Hom.mk (𝟙 ((Center.forget (SVec ℂ)).obj Y)) comm
    have hg : IsIso ((Center.forget (SVec ℂ)).map g) :=
      inferInstanceAs (IsIso (𝟙 ((Center.forget (SVec ℂ)).obj Y)))
    have : IsIso g := isIso_of_reflects_iso g (Center.forget (SVec ℂ))
    exact ⟨(Center.forget (SVec ℂ)).obj Y, ⟨asIso g⟩⟩
  · rintro ⟨X, ⟨i⟩⟩ U
    have h1 := Center.Hom.comm i.hom U
    have h2 : (((Center.ofBraided (SVec ℂ)).obj X).2.β U).hom =
        (β_ X U).hom := rfl
    have h3 := BraidedCategory.braiding_naturality_left ((Center.forget (SVec ℂ)).map i.hom) U
    rw [h2] at h1
    have hepi : Epi ((Center.forget (SVec ℂ)).map i.hom ▷ U) := inferInstance
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact (cancel_epi ((Center.forget (SVec ℂ)).map i.hom ▷ U)).1 (h1.trans h3.symm)

end Sixteen

end CatLib.TensorCategory
