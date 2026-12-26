/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.TensorCategory.LocalModule.FreeFunctor
public import CatLib.FusionCategory.ModularExtension.Product
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
open CatLib
/-! # Transport of the product of modular extensions over super vector spaces -/

universe u u₁ u₂ u₃ u₄

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits

section Transport

variable {B : Type u} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {Z' : Type u₄} [Category.{0} Z'] [Preadditive Z'] [Linear ℂ Z'] [MonoidalCategory Z']
  [BraidedCategory Z']

omit [BraidedCategory B] in
open MonObj in
/-- The diagonal condensation depends on the condensed object only up to isomorphism: if
`(Z, j)` is the diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ`, and `ψ'` is
isomorphic to `ψ`, then it is their diagonal condensation along `ψ'`. -/
theorem IsDiagonalCondensation.of_obj_iso {ι : B ⥤ M} [ι.Monoidal] {ι' : (SVec ℂ) ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ ψ' : B} (h : IsDiagonalCondensation ι ι' j ψ) (t : ψ' ≅ ψ) :
    IsDiagonalCondensation ι ι' j ψ' := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, hH⟩ := h
  let s : T.obj (ι.obj ψ', ι'.obj (SVec.oddLine ℂ)) ≅ T.obj (ι.obj ψ, ι'.obj (SVec.oddLine ℂ)) :=
    T.mapIso ((ι.mapIso t).prod (Iso.refl (ι'.obj (SVec.oddLine ℂ))))
  let b' : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ', ι'.obj (SVec.oddLine ℂ))) :=
    { pt := b.pt
      fst := b.fst
      snd := b.snd ≫ s.inv
      inl := b.inl
      inr := s.hom ≫ b.inr
      inl_fst := b.inl_fst
      inl_snd := by rw [← Category.assoc, b.inl_snd, zero_comp]
      inr_fst := by rw [Category.assoc, b.inr_fst, comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc b.inr, b.inr_snd, Category.id_comp, Iso.hom_inv_id] }
  have hb' : b'.IsBilimit := isBinaryBilimitOfTotal b' (by
    change b.fst ≫ b.inl + (b.snd ≫ s.inv) ≫ s.hom ≫ b.inr = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact IsBilimit.binary_total hb)
  have hφ' : (((s.hom ≫ b.inr) ≫ e.inv) ⊗ₘ ((s.hom ≫ b.inr) ≫ e.inv)) ≫ μ[A] =
      ((s.hom ⊗ₘ s.hom) ≫ φ.hom) ≫ η[A] := by
    rw [Category.assoc (s.hom ⊗ₘ s.hom), ← hφ, Category.assoc s.hom, ← tensorHom_comp_tensorHom,
      Category.assoc]
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, inferInstance,
    hT, hT', A, inferInstance, inferInstance, hA, ⟨b', e, ⟨hb'⟩, hη, (s ⊗ᵢ s) ≪≫ φ, hφ'⟩, hH⟩

end Transport

section SVec

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]

/-- Two full embeddings of `sVec` in `B` with the same essential image send the fermion to
isomorphic objects: an object of `sVec` whose endomorphisms are the scalars is the unit object
or the fermion, and the unit object goes to the unit object. -/
theorem _root_.CatLib.SVec.nonempty_obj_fermion_iso_of_essImage_eq_essImage (η η' : (SVec ℂ) ⥤ B) [η.Monoidal]
    [η'.Monoidal] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] [η'.Additive] [η'.Linear ℂ]
    [η'.Full] [η'.Faithful] (h : η.essImage = η'.essImage) :
    Nonempty (η'.obj (SVec.oddLine ℂ) ≅ η.obj (SVec.oddLine ℂ)) := by
  have hmem : η'.essImage (η.obj (SVec.oddLine ℂ)) := by
    rw [← h]
    exact η.obj_mem_essImage _
  obtain ⟨X, ⟨i⟩⟩ := hmem
  have h1 : Module.finrank ℂ (X ⟶ X) = 1 := by
    have e1 := (LinearEquiv.ofBijective (η'.mapLinearMap ℂ (X := X) (Y := X))
      ⟨η'.map_injective, η'.map_surjective⟩).finrank_eq
    have e2 := (Linear.homCongr ℂ i i).finrank_eq
    have e3 := (LinearEquiv.ofBijective
      (η.mapLinearMap ℂ (X := (SVec.oddLine ℂ)) (Y := (SVec.oddLine ℂ)))
      ⟨η.map_injective, η.map_surjective⟩).finrank_eq
    have : FiniteDimensional ℂ ((SVec.oddLine ℂ) ⟶ (SVec.oddLine ℂ)) :=
      AdmitsLocallyFinite.finite_hom (k := ℂ) _ _
    rw [e1, e2, ← e3]
    exact finrank_endomorphism_simple_eq_one ℂ (SVec.oddLine ℂ)
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := (SVec ℂ))
  have hX : Simple X := simple_of_finrank_end_eq_one ℂ X h1
  rcases SVec.simple_iso_unit_or_odd ℂ X with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact absurd ⟨η.preimageIso (i.symm ≪≫ η'.mapIso e ≪≫ (Functor.Monoidal.εIso η').symm ≪≫
      Functor.Monoidal.εIso η)⟩ (SVec.oddLine_not_unit ℂ)
  · exact ⟨η'.mapIso e.symm ≪≫ i⟩

end SVec

end CatLib.TensorCategory
