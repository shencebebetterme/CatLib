/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.ModularExtension.Relative.Diagonal
public import CatLib.FusionCategory.ModularExtension.Relative.Recognition
public import CatLib.FusionCategory.ModularExtension.RelativeProduct
public import CatLib.FusionCategory.ModularExtension.MinimalClasses
public import CatLib.FusionCategory.Fermionic.OddLine

@[expose] public section

/-!
# Relative products over super vector spaces

The relative product over a symmetric fusion category `E` glues the two copies of `E` by an algebra
in a Deligne product.  For `E = sVec` this algebra is `𝟙 ⊕ X`, with `X` the product of the two
fermions, so the relative product is the relative product over `sVec`.

* `CatLib.TensorCategory.isGluingAlgebra_sVec_iff`: the gluing algebra of `sVec`.
* `CatLib.TensorCategory.isRelativeProductOverSVec_iff_exists_isRelativeProduct`: the theorem.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CatLib CatLib.FusionCategory CatLib.FusionCategory.RelativeProduct

universe u u₁ u₂ u₃

namespace CatLib.TensorCategory

set_option maxHeartbeats 700000

section Algebra

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₂} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {ι : (SVec ℂ) ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : (SVec ℂ) ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {T : M × N ⥤ P} [T.Monoidal]

open MonObj in
/-- **The gluing algebra of `sVec`** in a Deligne product is `𝟙 ⊕ X`, with `X` the product of the
two fermions and an isomorphism `X ⊗ X ≅ 𝟙` as multiplication on `X`. -/
theorem isGluingAlgebra_sVec_iff (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P}
    [MonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A) :
    IsGluingAlgebra (ι.prod κ ⋙ T) A ↔
      ∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj (SVec.oddLine ℂ), κ.obj (SVec.oddLine ℂ)))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (ι.obj (SVec.oddLine ℂ), κ.obj (SVec.oddLine ℂ)) ⊗
              T.obj (ι.obj (SVec.oddLine ℂ), κ.obj (SVec.oddLine ℂ)) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] :=
  let ⟨t⟩ := Fermionic.oddLine.square
  isGluingAlgebra_iff_of_involution ι κ T (SVec.oddLine_not_unit ℂ)
    (fun X _ => SVec.simple_iso_unit_or_odd ℂ X) t hT hb hA

end Algebra

namespace MinimalExtension

/-- **The gluing algebra of super vector spaces** on a given direct sum of `𝟙` and
`T (ι f, κ f)`. -/
theorem exists_isGluingAlgebra {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] {η : (SVec ℂ) ⥤ C} [η.Braided]
    (hη : IsBraidedFusionOver ℂ η) (E₁ : MinimalExtension C) (E₂ : MinimalExtension (SVec ℂ))
    {P : Type u₁} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T)
    {b : BinaryBicone (𝟙_ P) (T.obj (E₁.ι.obj (η.obj (SVec.oddLine ℂ)), E₂.ι.obj (SVec.oddLine ℂ)))}
    (h : b.IsBilimit) :
    ∃ _ : MonObj b.pt, IsConnectedEtaleAlgebraObject ℂ b.pt ∧
      IsGluingAlgebra ((η ⋙ E₁.ι).prod E₂.ι ⋙ T) b.pt := by
  obtain ⟨_, _, _, _, _, _, -⟩ := hη
  obtain ⟨t⟩ := Fermionic.oddLine.square
  exact exists_isGluingAlgebra_of_involution (η ⋙ E₁.ι) E₂.ι T (SVec.oddLine_not_unit ℂ)
    (fun X _ => SVec.simple_iso_unit_or_odd ℂ X) t hT hb h

end MinimalExtension

section Diagonal

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  {ι : (SVec ℂ) ⥤ M} [ι.Braided] {ι' : (SVec ℂ) ⥤ K} [ι'.Braided]

/-- **The diagonal algebra on a given direct sum exists and is unique.**  On the point of any
direct sum of `𝟙` and `T (ι f, ι' f)` there is a structure of connected étale algebra, and any
two of them give isomorphic algebras. -/
theorem exists_isCondensable_and_nonempty_mon_iso_diagonal (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') {T : M × K ⥤ P} [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hT' : IsProdBraided T)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj (SVec.oddLine ℂ), ι'.obj (SVec.oddLine ℂ))))
    (hb : b.IsBilimit) :
    (∃ _ : MonObj b.pt, IsConnectedEtaleAlgebraObject ℂ b.pt) ∧
      ∀ m₁ m₂ : MonObj b.pt,
        (letI := m₁; IsConnectedEtaleAlgebraObject ℂ b.pt) → (letI := m₂; IsConnectedEtaleAlgebraObject ℂ b.pt) →
          Nonempty ((letI := m₁; Mon.mk b.pt) ≅ (letI := m₂; Mon.mk b.pt)) := by
  have := hι.isFusion
  have := hι'.isFusion
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  have := hι'.additive
  have := hι'.linear
  have := hι'.full
  have := hι'.faithful
  obtain ⟨t⟩ := Fermionic.oddLine.square
  obtain ⟨m, hm, -⟩ := exists_isGluingAlgebra_of_involution ι ι' T
    (SVec.oddLine_not_unit ℂ) (fun X _ => SVec.simple_iso_unit_or_odd ℂ X) t hT hT' hb
  refine ⟨⟨m, hm⟩, fun m₁ m₂ h₁ h₂ => ?_⟩
  have := hT.isFusion
  let _ := AdmitsMultitensor.rigidCategory ℂ P
  let _ := AdmitsFusion.withDuals ℂ P
  let _ := Abelian.hasFiniteBiproducts (C := P)
  let F := ι.prod ι' ⋙ T
  let X := F.obj (SVec.oddLine ℂ, SVec.oddLine ℂ)
  let ε : X ⊗ X ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (Iso.prod t t) ≪≫ (Functor.Monoidal.εIso F).symm
  let u := hb.isLimit.conePointUniqueUpToIso (BinaryBiproduct.isLimit _ _)
  exact TwoSummandAlgebra.Splitting.nonempty_iso_of_involution ℂ ε h₁ h₂ u u

end Diagonal

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type (max 1 u₂)} [Category.{0} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : B ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  {κ : (SVec ℂ) ⥤ N} [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  {j : B ⥤ Z} [j.Braided]

/-- For a fixed marking, gluing over `sVec` amounts to condensing the two marked fermions. -/
theorem isDiagonalCondensation_iff_isRelativeProduct {η : SVec ℂ ⥤ B} [η.Braided]
    (hη : IsBraidedFusionOver ℂ η) (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) :
    IsDiagonalCondensation ι κ j (η.obj (SVec.oddLine ℂ)) ↔
      IsRelativeProduct η (𝟭 (SVec ℂ)) ι κ j (η ⋙ j) := by
  have := hη.isFusion
  have := hη.additive
  have := hη.linear
  have := hη.full
  have := hη.faithful
  have := hι.isFusion
  have := hκ.isFusion
  let _ := Functor.constUnitMonoidalB B (D := N)
  constructor
  · rintro ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hX, H,
      _, h₁, h₂, h₃, u, _, hu⟩
    obtain ⟨e, _⟩ := exists_prod'_const_iso ι T
    have hfree : IsFreeOn _ A (j ⋙ H) :=
      ⟨u ≫ (Functor.associator j H (LocalModules.forget A)).inv, inferInstance, fun b => by
        simpa using hu b⟩
    exact isRelativeProduct_of_isCondensation hη hι hκ hT hb hA
        ((isGluingAlgebra_sVec_iff (ι := η ⋙ ι) hT hb hA).2 hX)
          ⟨H, _, h₁, h₂, h₃, hfree.of_iso_left e⟩
  · rintro ⟨-, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA, hL, H,
      _, h₁, h₂, h₃, h₄, -⟩
    exact ⟨P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      ‹_›, ‹_›, T, ‹_›, hT, hb, A, ‹_›, ‹_›, hA, (isGluingAlgebra_sVec_iff hT hb hA).1
        ((IsGluingAlgebra.id_comp_iff (η ⋙ ι) κ T).1 hL), H, ‹_›, h₁, h₂, h₃, h₄⟩

/-- **The relative product over `sVec` is the relative product over `E` for `E = sVec`**: some
embedding of `sVec` onto the Müger centre of `B` makes `(Z, j)` the product of the extension
`(M, ι)` of `B` and the extension `(N, κ)` of `sVec`. -/
theorem isRelativeProductOverSVec_iff_exists_isRelativeProduct [AdmitsFusion ℂ B]
    (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ) :
    IsRelativeProductOverSVec ι κ j ↔
      ∃ (η : (SVec ℂ) ⥤ B) (_ : η.Braided), IsRelativeProduct η (𝟭 (SVec ℂ)) ι κ j (η ⋙ j) := by
  constructor
  · rintro ⟨η, _, _, _, _, _, e, hd⟩
    have hη : IsBraidedFusionOver ℂ η := ⟨inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, e.symm⟩
    exact ⟨η, inferInstance, (isDiagonalCondensation_iff_isRelativeProduct hη hι hκ).mp hd⟩
  · rintro ⟨η, _, h⟩
    have hη : IsBraidedFusionOver ℂ η := h.1
    exact ⟨η, inferInstance, hη.additive, hη.linear, hη.full, hη.faithful, hη.essImage_eq.symm,
      (isDiagonalCondensation_iff_isRelativeProduct hη hι hκ).mpr h⟩

end CatLib.TensorCategory
