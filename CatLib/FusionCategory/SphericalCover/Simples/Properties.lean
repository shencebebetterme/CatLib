/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.SphericalCover.Simples.
-/
module
public import CatLib.TensorCategory.SimpleUnit.Laws
/-
The spherical cover of a fusion category is a fusion category; its simple objects and its rank.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable.Properties
public import CatLib.FusionCategory.SphericalCover.Additive
public import CatLib.FusionCategory.SphericalCover.Frame
public import CatLib.FusionCategory.SphericalCover.Simples
public import CatLib.TensorCategory.SimpleClassSum.Properties

@[expose] public section
open CatLib
/-! # The spherical cover of a fusion category is a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace CatLib.TensorCategory

namespace SphericalCover

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [AdmitsFusion k C]

/-- **The spherical cover of a fusion category is a fusion category.** Let `C` be a fusion
category over an algebraically closed field in which `2` is invertible. Then its spherical
cover is a fusion category. -/
theorem isFusion (h2 : (2 : k) ≠ 0) : AdmitsFusion k (SphericalCover C) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := exists_isNormalizedFrame_out k (C := C)
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : HasFiniteBiproducts C := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete (SphericalCover C) := isIdempotentComplete
  have : HasFiniteBiproducts (SphericalCover C) := hasFiniteBiproducts k
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ (SphericalCover C)))) :=
    algebraMap_end_bijective (𝟙_ (SphericalCover C)) (AdmitsTensor.unit_scalars (k := k) (C := C))
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_regular hN (nonempty_decomp_out k) h2
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    (finite_hom fun V W => AdmitsLocallyFinite.finite_hom V W) (signObj hN)
    (exists_signObj_hom_ne_zero hN (nonempty_decomp_out k) h2)
    ⟨inferInstance⟩ inferInstance inferInstance hunit

/-- **The simple objects of the spherical cover.** Let `C` be a fusion category over an
algebraically closed field in which `2` is invertible. For some normalised frame on the
representatives of the classes of simple objects of `C`, the objects of
`CatLib.TensorCategory.SphericalCover.signObj`, a representative with one of its two structures, are simple
objects of the spherical cover, and every simple object of the cover is isomorphic to one of
them. -/
theorem exists_simple_signObj (h2 : (2 : k) ≠ 0) :
    ∃ (q : ∀ a : SimpleClass C, ExactPairing (a.repᘁ : C) a.rep) (d : SimpleClass C → k)
      (hN : @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ (SimpleClass C) (fun a => a.rep)
        (fun a => (a.repᘁ : C)) (fun _ => inferInstance) q d),
      (∀ t, Simple (signObj hN t)) ∧
        ∀ A : SphericalCover C, Simple A → ∃ t, Nonempty (A ≅ signObj hN t) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨q, d, hN⟩ := exists_isNormalizedFrame_out k (C := C)
  have hP : AdmitsFusion k (SphericalCover C) := isFusion k h2
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (SphericalCover C))
  have hsimple : ∀ t, Simple (signObj hN t) := fun t =>
    (HasSimpleBiproducts.decompose (signObj hN t)).simple_of_bijective k
      (algebraMap_end_frameObj_bijective hN t.1 _ _)
  refine ⟨q, d, hN, hsimple, fun A hA => ?_⟩
  obtain ⟨t, f, hf⟩ := exists_signObj_hom_ne_zero hN (nonempty_decomp_out k) h2 A
    (id_nonzero A)
  have := SemisimpleAbelian.isIso_of_simple_of_isLocallyFinite k (hsimple t) hA f hf
  exact ⟨t, ⟨(asIso f).symm⟩⟩

end Fusion

end SphericalCover

end CatLib.TensorCategory
