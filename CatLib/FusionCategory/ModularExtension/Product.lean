/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.ConstMonoidal
public import CatLib.FusionCategory.ModularExtension.Basic
public import CatLib.TensorCategory.Module.AlgebraTensor
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.LocalModule.Braided
public import CatLib.TensorCategory.ProdBraided

@[expose] public section
/-! # The product of modular extensions over super vector spaces -/

universe u u₁ u₂ u₃

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Limits

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

section Unbundled

variable {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

open MonObj in
/-- The braided category `Z` with the monoidal functor `j : B ⥤ Z` is obtained from the braided
category `M` with the monoidal functor `ι : B ⥤ M` and the braided category `K` with the
functor `ι' : sVec ⥤ K` by Deligne product followed by condensation of the diagonal object
`X = ι ψ ⊠ ι' f`, where `ψ` is an object of `B` and `f` is the fermion of `sVec`.  That is,
there are

* a Deligne product `P` of `M` and `K`: a braided `ℂ`-linear monoidal category with bilinear
  tensor product and a monoidal functor `T : M × K ⥤ P`, braided for the product braiding,
  that exhibits `P` as the Deligne product of the linear categories `M` and `K`; moreover `P`
  has coequalizers and its tensor product preserves them in each variable;
* a condensable algebra `A` in `P` that is the algebra `𝟙 ⊕ X` for `X = T (ι ψ, ι' f)`: its
  underlying object is a direct sum of the unit object and `X`, its unit is the inclusion of
  the summand `𝟙`, and its multiplication on `X ⊗ X` is an isomorphism `X ⊗ X ≅ 𝟙` followed by
  the unit;
* a `ℂ`-linear braided monoidal equivalence `H` from `Z` to the category of local `A`-modules
  in `P` under which `j` becomes the free module functor `c ↦ T (ι c, 𝟙) ⊗ A`: there is a
  monoidal natural transformation `u` from `c ↦ T (ι c, 𝟙)` to the underlying object of
  `H (j c)` such that the module map `T (ι c, 𝟙) ⊗ A ⟶ H (j c)` induced by `u` is an
  isomorphism for every `c`. -/
def IsDiagonalCondensation (ι : B ⥤ M) [ι.Monoidal] (ι' : (SVec ℂ) ⥤ K) (j : B ⥤ Z)
    [j.Monoidal] (ψ : B) : Prop :=
  ∃ (P : Type (max u₁ u₂)) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
    (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
    (_ : MonoidalLinear ℂ P) (_ : HasCoequalizers P)
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
    (T : M × K ⥤ P) (_ : T.Monoidal),
    IsDeligneProduct ℂ T ∧ IsProdBraided T ∧
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A),
      IsConnectedEtaleAlgebraObject ℂ A ∧
      (∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj (SVec.oddLine ℂ)))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
        ∃ φ : T.obj (ι.obj ψ, ι'.obj (SVec.oddLine ℂ)) ⊗ T.obj (ι.obj ψ, ι'.obj (SVec.oddLine ℂ)) ≅ 𝟙_ P,
          ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) ∧
      ∃ (H : Z ⥤ LocalModules A) (_ : H.Braided),
        H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
        letI := Functor.constUnitMonoidalB B (D := K)
        ∃ u : Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T ⟶
            j ⋙ H ⋙ LocalModules.forget A,
          NatTrans.IsMonoidal u ∧ ∀ c : B, IsIso (u.app c ▷ A ≫ ((j ⋙ H).obj c).obj.a)

end Unbundled

end CatLib.TensorCategory
