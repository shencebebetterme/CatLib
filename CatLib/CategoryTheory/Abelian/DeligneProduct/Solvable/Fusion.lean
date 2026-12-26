/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Rigid

@[expose] public section
open CatLib
/-!
# A Deligne product of fusion categories is a fusion category

`CatLib.TensorCategory.IsDeligneProduct.isFusion`, the variant of
`CatLib.TensorCategory.isFusion_of_isDeligneProduct` that asks neither a braiding nor duals of the product.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

section Fusion

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

/-- D.1. The Deligne product of two fusion categories over an algebraically closed field is a
fusion category (no braiding or duals asked of the product). -/
theorem IsDeligneProduct.isFusion [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) : AdmitsFusion k E := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  have oC : HomOrthogonal (fun a : SimpleClass C => a.rep) := SimpleClass.homOrthogonal_out
  have oD : HomOrthogonal (fun a : SimpleClass D => a.rep) := SimpleClass.homOrthogonal_out
  have sC : ∀ (a : SimpleClass C) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  have sD : ∀ (a : SimpleClass D) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep := fun a f =>
    AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.rep, p.2.rep)
  have o : HomOrthogonal S := hT.homOrthogonal oC oD
  have hs : ∀ p (f : S p ⟶ S p), ∃ c : k, f = c • 𝟙 (S p) := fun p =>
    hT.exists_eq_smul_id (sC p.1) (sD p.2)
  have hdec : ∀ Z : E, Nonempty (Semisimple.Decomposition S Z) :=
    hT.nonempty_decomposition oC oD sC sD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k)
  have := hT.hasFiniteBiproducts
  have : HasBinaryBiproducts E := hasBinaryBiproducts_of_finite_biproducts E
  let _ : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  let _ : RigidCategory D := AdmitsMultitensor.rigidCategory k D
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := AdmitsLocallyFinite.hasFiniteBiproducts k D
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := D)
  have hadd : MonoidalPreadditive E := hT.monoidalPreadditiveB
  have hlin : MonoidalLinear k E := hT.monoidalLinear
  refine SemisimpleAbelian.isFusion_of_split_family k S hs (fun i j hij f => o.eq_zero hij f)
    (fun Z => ?_) hT.nonempty_rigidCategory hadd hlin
    (hT.bijective_algebraMap_end_unit AdmitsTensor.unit_scalars AdmitsTensor.unit_scalars)
  obtain ⟨DZ⟩ := hdec Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

end Fusion

end CatLib.TensorCategory
