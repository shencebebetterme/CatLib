/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.ModularExtension.Relative.CanonicalAlgebra
public import CatLib.FusionCategory.ModularExtension.Relative.Triple

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-!
# Local modules from a central triple

A central triple of extensions `(M, ι)`, `(N, κ)` and `(Z, j)` determines each of `Z` and `N` by the
two other ones.

* `CatLib.TensorCategory.IsCentralTriple.isEquivalentExtension_glue`: `Z` is the category of local modules over
  the gluing algebra of `E` in the Deligne product of `M` and `N`.
* `CatLib.TensorCategory.IsCentralTriple.isEquivalentExtension_canonicalAlgebra`: `N`, with the reverse
  braiding, is the category of local modules over the canonical algebra of `C` in the Deligne
  product of `Z`, with the reverse braiding, and `M`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)

universe v₀ v₁ v u₀ u₁ u₂ u₃ u₄ u₅ u₆

namespace CatLib.TensorCategory

namespace RevBraided

variable {M : Type u₂} [Category.{v} M] {D : Type u₅} [Category.{v₁} D]

/-- A functor on `M`, as a functor on `M` with the braiding reversed twice. -/
def ofRevRev (x : M ⥤ D) : RevBraided (RevBraided M) ⥤ D :=
  x

instance [MonoidalCategory M] [BraidedCategory M] [MonoidalCategory D] [BraidedCategory D]
    (x : M ⥤ D) [x.Braided] : (ofRevRev x).Braided :=
  inferInstanceAs x.Braided

theorem isCentralEmbedding_ofRevRev [Preadditive M] [Linear ℂ M] {F : Type u₅} [Category.{v} F]
    [Preadditive F] [Linear ℂ F] [MonoidalCategory F] [MonoidalPreadditive F] [MonoidalLinear ℂ F]
    {x : M ⥤ Center F} (h : IsCentralEmbedding x) : IsCentralEmbedding (ofRevRev x) :=
  ⟨h.additive, h.linear, h.full, h.faithful⟩

end RevBraided

namespace IsCentralTriple

open LocalModules CatLib.FusionCategory.RelativeProduct

variable {E : Type u₀} [Category.{v₀} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsFusion ℂ E]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [AdmitsFusion ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N] [AdmitsFusion ℂ N]
  {Z : Type u₄} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [AdmitsFusion ℂ Z]
  {F : Type u₅} [Category.{v} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F] [AdmitsFusion ℂ F]
  {P : Type u₆} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasFiniteBiproducts P]
  [AdmitsFusion ℂ P] [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {η : E ⥤ C} [η.Braided] {ι : C ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] {κ : E ⥤ N}
  [κ.Braided] {j : C ⥤ Z} [j.Braided] {a : M ⥤ Center F} [a.Braided]
  {b : N ⥤ Center F} [b.Braided] {z : RevBraided Z ⥤ Center F} [z.Braided]

omit [AdmitsFusion ℂ C] in
/-- **The third extension of a central triple** is the category of local modules over the gluing
algebra. -/
theorem isEquivalentExtension_glue [MonoidalPreadditive E] [MonoidalLinear ℂ E]
    [RightRigidCategory E] [η.Additive] [η.Linear ℂ] [κ.Additive] [κ.Linear ℂ] [κ.Full]
    (h : IsCentralTriple η ι κ j a b z) (hM : HasTrivialMugerCenter M)
    (hN : HasTrivialMugerCenter N) (hι : braidedCentralizer ι.essImage ≤ (η ⋙ ι).essImage)
    (dM : fusionGlobalFPDim (C := M) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (dN : fusionGlobalFPDim (C := N) ℂ = fusionGlobalFPDim (C := E) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (dZ : fusionGlobalFPDim (C := Z) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)] [hb : Fact (IsProdBraided T)]
    {A : P} [MonObj A] [IsCommMonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A) (i : glue (η ⋙ ι) κ T ≅ A)
    [IsMonHom i.hom] (hd : ∀ c, Centralizes ((ι ⋙ fstFunctor T).obj c) A) :
    LinearBraidedEquivalence.Over ℂ (freeOn (ι ⋙ fstFunctor T) A hd) j := by
  have : Fact (IsProdBraided (revRev T)) := hb
  let _ : (RevBraided.toRev (RevBraided.toRev ι)).Braided := inferInstanceAs ι.Braided
  have hσ := (MonoidallyIso.assoc η ι (a ⋙ Center.forget F)).trans h.monoidallyIso_right
  refine canonicalAlgebra.isEquivalentExtension_fst (M₁ := RevBraided M)
    (RevBraided.toRev (η ⋙ ι)) κ (revRev T) (RevBraided.hasTrivialMugerCenter_iff.2 hM) hN hA i
    (RevBraided.ofRevRev a) (RevBraided.isCentralEmbedding_ofRevRev h.isCentralEmbedding_left)
    b h.isCentralEmbedding_right z h.isCentralEmbedding_rev h.centralize_left_right
    h.centralize_left_rev h.centralize_right_rev hσ ?_ ?_
    (RevBraided.toRev (RevBraided.toRev ι)) hι hd j h.monoidallyIso_rev
  · change _ ≤ fusionGlobalFPDim (C := M) ℂ * _
    rw [h.FPdimCat_eq, dM, dN]
    exact le_of_eq (by ring)
  · change fusionGlobalFPDim (C := M) ℂ * _ ≤ _
    rw [dM, dN, dZ]
    exact le_of_eq (by ring)

omit [AdmitsFusion ℂ E] in
/-- **The second extension of a central triple**, with the reverse braiding, is the category of
local modules over the canonical algebra of `C`. -/
theorem isEquivalentExtension_canonicalAlgebra [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RightRigidCategory C] [j.Additive] [j.Linear ℂ] [ι.Full] (h : IsCentralTriple η ι κ j a b z)
    (hM : HasTrivialMugerCenter M) (hZ : HasTrivialMugerCenter Z)
    (hι : braidedCentralizer (η ⋙ ι).essImage ≤ ι.essImage)
    (dM : fusionGlobalFPDim (C := M) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (dN : fusionGlobalFPDim (C := N) ℂ = fusionGlobalFPDim (C := E) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (dZ : fusionGlobalFPDim (C := Z) ℂ = fusionGlobalFPDim (C := C) ℂ * fusionGlobalFPDim (C := E) ℂ)
    (T : RevBraided Z × M ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)]
    [hb : Fact (IsProdBraided T)] {A : P} [MonObj A] [IsCommMonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A)
    (i : canonicalAlgebra j ι T ≅ A) [IsMonHom i.hom]
    (hd : ∀ c, Centralizes (((η ⋙ ι) ⋙ sndFunctor T).obj c) A) :
    LinearBraidedEquivalence.Over ℂ (freeOn ((η ⋙ ι) ⋙ sndFunctor T) A hd) (RevBraided.toRev κ) := by
  refine canonicalAlgebra.isEquivalentExtension_snd j ι T hZ hM hA i z h.isCentralEmbedding_rev a
    h.isCentralEmbedding_left (RevBraided.ofRevRev b)
    (RevBraided.isCentralEmbedding_ofRevRev h.isCentralEmbedding_right)
    (fun X Y => (h.centralize_left_rev Y X).symm) (fun X Y => (h.centralize_right_rev Y X).symm)
    h.centralize_left_right h.monoidallyIso_rev.symm ?_ ?_ (η ⋙ ι) hι hd (RevBraided.toRev κ)
    ((MonoidallyIso.assoc η ι (a ⋙ Center.forget F)).trans h.monoidallyIso_right)
  · rw [h.FPdimCat_eq, dM, dZ]
    exact le_of_eq (by ring)
  · change _ ≤ fusionGlobalFPDim (C := N) ℂ * _
    rw [dM, dN, dZ]
    exact le_of_eq (by ring)

end IsCentralTriple

end CatLib.TensorCategory
