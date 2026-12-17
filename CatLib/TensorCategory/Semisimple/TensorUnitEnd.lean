/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:58:34 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.UnitDecomposition
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Algebra.Algebra.Pi

/-! # Endomorphisms of the unit in a multiring category (EGNO 4.3.1)

The tensor ideal argument uses only biexactness. Reducedness and semisimplicity
hold over any field. Algebraic closedness identifies each residue field with the base.
-/

@[expose] public section
namespace CatLib.MultiringCategory
open CategoryTheory Limits MonoidalCategory
open scoped Classical

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

include k

/-- A square-zero endomorphism `a` of the unit annihilates its image `J`.
Consequently `J ⊗ J` vanishes, and tensor idempotence gives `J = 0`. -/
theorem isReduced_end_tensorUnit : IsReduced (End (𝟙_ C)) := by
  rw [isReduced_iff_pow_one_lt 2 (by decide)]
  intro a ha
  have h : a.asHom ≫ a.asHom = 0 := by
    simpa only [pow_two, End.mul_asHom, End.zero_asHom] using congrArg End.asHom ha
  let i := image.ι a.asHom
  let p := factorThruImage a.asHom
  have ip : i ≫ p = 0 := by
    apply (cancel_epi p).1
    apply (cancel_mono i).1
    rw [← Category.assoc p, Category.assoc (p ≫ i), comp_zero, zero_comp]
    simpa only [p, i, image.fac] using h
  let J := image a.asHom
  have ep : Epi (J ◁ p) := by simpa using epi_tensorHom k (𝟙 J) p
  have z := IsZero.of_epi_eq_zero (J ◁ p) (whiskerLeft_eq_zero_of_unit_subobject k i p ip)
  let := isIso_whiskerLeft_unit_subobject k i
  have zj : IsZero J := z.of_iso ((ρ_ J).symm ≪≫ (asIso (J ◁ i)).symm)
  apply End.ext
  change a.asHom = 0
  rw [← image.fac a.asHom, zj.eq_zero_of_src (image.ι a.asHom), comp_zero]

omit k in
@[instance_reducible] private def unitEndCommRing (C : Type*) [Category* C] [Abelian C] [MonoidalCategory C] :
    CommRing (End (𝟙_ C)) where
  __ := (inferInstance : Ring (End (𝟙_ C)))
  mul_comm f g := End.ext (tensorUnit_comp_comm g.asHom f.asHom)

/-- EGNO 4.3.1 over any field. The finite-dimensional reduced commutative
ring `End (𝟙_ C)` is semisimple. -/
theorem isSemisimpleRing_end_tensorUnit : IsSemisimpleRing (End (𝟙_ C)) := by
  let := unitEndCommRing C
  let : FiniteDimensional k (End (𝟙_ C)) := End.linearEquiv.symm.finiteDimensional
  let : IsArtinianRing (End (𝟙_ C)) := isArtinian_of_tower k inferInstance
  let := isReduced_end_tensorUnit (C := C) k
  exact IsArtinianRing.isSemisimpleRing_of_isReduced (End (𝟙_ C))

omit [MultiringCategory k C] in
private theorem split_reduced_algebra (A : Type*) [CommRing A] [Algebra k A]
    [FiniteDimensional k A] [IsReduced A] [IsAlgClosed k] :
    ∃ n : ℕ, Nonempty (A ≃ₐ[k] (Fin n → k)) := by
  let : IsArtinianRing A := isArtinian_of_tower k inferInstance
  let := Fintype.ofFinite (MaximalSpectrum A)
  let e (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  exact ⟨_, ⟨((IsArtinianRing.equivPi A).restrictScalars k).trans
    ((AlgEquiv.piCongrRight e).trans
      (AlgEquiv.piCongrLeft' k (fun _ => k) (Fintype.equivFin (MaximalSpectrum A))))⟩⟩

/-- EGNO 4.3.1 over an algebraically closed field, as an equivalence of
`k`-algebras with the product of `n` copies of `k`. -/
theorem exists_end_tensorUnit_algEquiv_pi [IsAlgClosed k] :
    ∃ n : ℕ, Nonempty (End (𝟙_ C) ≃ₐ[k] (Fin n → k)) := by
  let := unitEndCommRing C
  let : FiniteDimensional k (End (𝟙_ C)) := End.linearEquiv.symm.finiteDimensional
  let := isReduced_end_tensorUnit (C := C) k
  exact split_reduced_algebra k (End (𝟙_ C))

end CatLib.MultiringCategory
