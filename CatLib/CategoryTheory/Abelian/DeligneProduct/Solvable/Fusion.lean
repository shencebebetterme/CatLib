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

Rigidity of a Deligne product follows from rigidity of its factors, so
this result also applies before constructing a ribbon structure.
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

/-- A monoidal Deligne product of multifusion categories is multifusion. -/
theorem IsDeligneProduct.isMultifusion [AdmitsMultifusion k C] [AdmitsMultifusion k D]
    (hT : IsDeligneProduct k T) : AdmitsMultifusion k E := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.rep, p.2.rep)
  obtain ⟨o, hs, hdec⟩ := hT.simplePairs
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
  have orth (i j) (hij : i ≠ j) (f : S i ⟶ S j) : f = 0 := o.eq_zero hij f
  refine SemisimpleAbelian.isMultifusion_of_family k S
    (SemisimpleAbelian.eq_zero_or_isIso_of_split k S (fun p => (hs p).exists_smul) orth)
    (SemisimpleAbelian.finite_hom_of_split k S (fun p => (hs p).exists_smul) orth)
    (fun Z => ?_) hT.nonempty_rigidCategory hadd hlin
  obtain ⟨DZ⟩ := hdec Z
  obtain ⟨b, hb, hbil⟩ := DZ.exists_bicone
  exact ⟨DZ.n, DZ.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩

/-- D.1. The Deligne product of two fusion categories over an algebraically closed field is a
fusion category (no braiding or duals asked of the product). -/
theorem IsDeligneProduct.isFusion [AdmitsFusion k C] [AdmitsFusion k D]
    (hT : IsDeligneProduct k T) : AdmitsFusion k E :=
  hT.isMultifusion.fusion
    (hT.bijective_algebraMap_end_unit AdmitsTensor.unit_scalars AdmitsTensor.unit_scalars)

end Fusion

end CatLib.TensorCategory
