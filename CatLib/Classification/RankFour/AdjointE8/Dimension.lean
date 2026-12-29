/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:28:06 +08:00
-/
module

public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.RankFour.ModelDimension
public import CatLib.Models.RankFour.DimensionOrbits
public import CatLib.Models.RankFour.AdjointE8
public import CatLib.FusionCategory.Grothendieck.DimensionClasses
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.Models.Fibonacci.Recognition

/-! # Intrinsic dimensions of the adjoint E₈ categorifications

Every realization admits a unique spherical pivot, and all markings are
intrinsic. The four possible global dimensions occur on actual scalar
conjugates of the even E₈ module category. Their tensor-class fibers are
equinumerous. In particular, classifying all tensor forms reduces to
classifying the pseudo-unitary forms, without a pseudo-unitarity assumption
on the initial category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory FusionTable FusionCenter ModelDimension Polynomial
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
universe u v

local notation "L" => Model.adjointE8.table_laws

/-- No permutation of the simple labels is hidden by tensor equivalence. -/
theorem trivial_automorphisms : Model.adjointE8.table.HasTrivialAutomorphisms := by
  decide +kernel

theorem based_iff (P Q : Realization ℂ L) :
    P.identification.BasedEquivalent Q.identification ↔
      TensorCategory.IsTensorEquivalent ℂ P.C Q.C :=
  Model.adjointE8.table_laws.based_iff P.identification Q.identification trivial_automorphisms

variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]

theorem unique_pivot (h : Model.adjointE8.Represents C) :
    Subsingleton (PivotalStructure C) := by
  obtain ⟨e,t⟩ := h.numbering
  let := Fintype.ofEquiv _ e
  exact Fibonacci.unique_pivot e (by rw [t]; decide +kernel)

theorem spherical (h : Model.adjointE8.Represents C) :
    ∃! p : PivotalStructure C, p.IsSpherical := by
  obtain ⟨e,_⟩ := h.numbering
  obtain ⟨p,hp⟩ := spherical_of_rank_four ((Nat.card_congr e.symm).trans (Nat.card_fin 4))
  exact ⟨p,hp,fun q _ => (unique_pivot h).elim q p⟩

theorem pivotal_iff_tensor (h : Model.adjointE8.Represents C)
    (p : PivotalStructure C) (q : PivotalStructure D) :
    PivotallyEquivalent ℂ p q ↔ TensorCategory.IsTensorEquivalent ℂ C D := by
  refine ⟨fun t => t.tensor,fun t => ?_⟩
  obtain ⟨E,m,_,l⟩ := (TensorCategory.isTensorEquivalent_iff ℂ C D).mp t
  let := unique_pivot h
  exact pivotallyEquivalent_of_unique p q E l

/-- The Perron root of the principal quartic. -/
def perron : ℂ := Model.adjointE8.table.globalFPDim

theorem pseudoUnitary_iff (h : Model.adjointE8.Represents C) :
    IsPseudoUnitary C ↔ TensorCategory.globalDim ℂ C = perron := by
  rw [isPseudoUnitary_iff_globalDim,h.globalFPDim_eq]
  rfl

/-- The characteristic polynomial has neither repeated nor complementary
factors in this row. -/
theorem dimensions (h : Model.adjointE8.Represents C) :
    aeval (TensorCategory.globalDim ℂ C) (principal .adjointE8) = 0 ∧
    aeval perron (principal .adjointE8) = 0 := by
  obtain ⟨p,hp,_⟩ := spherical h
  let s := simpleDoubleDualIso (C := C) ℂ
  have d := represented_dimension_data .adjointE8 h p hp s
  rw [FusionCategory.intrinsicDim_eq ℂ C s, perron,← h.globalFPDim_eq]
  have eq : polynomial .adjointE8 = principal .adjointE8 := by
    simp [polynomial,ModelDimension.multiplicity,complements]
  rw [← eq]
  exact ⟨d.1,d.2.1⟩

/-- Each admissible dimension is attained on a concrete scalar conjugate
of the even part of the right module category of the E₈ algebra. -/
theorem dimension_iff_conjugate (z : ℂ) :
    aeval z (principal .adjointE8) = 0 ↔
      ∃ σ : ℂ ≃ₐ[ℚ] ℂ, TensorCategory.globalDim ℂ (realization.conjugate σ.toRingEquiv).C = z := by
  constructor
  · intro root
    obtain ⟨σ,hσ⟩ := principal_conjugate _ (dimensions represents).1 root
    exact ⟨σ,(conjugate_globalDim (C := Category) σ.toRingEquiv).trans hσ⟩
  · rintro ⟨σ,rfl⟩
    exact (dimensions (C := (realization.conjugate σ.toRingEquiv).C)
      ⟨(realization.conjugate σ.toRingEquiv).identification⟩).1

theorem exists_pseudoUnitary_conjugate (P : Realization ℂ L) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, IsPseudoUnitary (P.conjugate σ.toRingEquiv).C := by
  obtain ⟨a,b⟩ := dimensions (C := P.C) ⟨P.identification⟩
  obtain ⟨σ,hσ⟩ := principal_conjugate _ a b
  exact ⟨σ,(pseudoUnitary_iff (C := (P.conjugate σ.toRingEquiv).C)
    ⟨(P.conjugate σ.toRingEquiv).identification⟩).mpr
    ((conjugate_globalDim (C := P.C) σ.toRingEquiv).trans hσ)⟩

/-- All unmarked tensor classes are parametrized by a quartic root and
a class of the Perron dimension. No uniqueness at a fixed root is presumed. -/
def dimensionEquiv :
    Quotient (Realization.tensorSetoid.{u,v} ℂ L) ≃
      {z : ℂ // aeval z (principal .adjointE8) = 0} × Realization.DimensionFiber L perron :=
  Realization.classesEquivFiber (fun P => (dimensions (C := P.C) ⟨P.identification⟩).1)
    perron fun _ root => by
      obtain ⟨σ,hσ⟩ := principal_conjugate _ root (dimensions represents).2
      exact ⟨σ.toRingEquiv,hσ⟩

theorem tensor_count :
    Nat.card (Quotient (Realization.tensorSetoid.{u,v} ℂ L)) =
      4 * Nat.card (Realization.DimensionFiber.{u,v} L perron) := by
  rw [Nat.card_congr dimensionEquiv,Nat.card_prod,card_adjointE8_roots]

end CatLib.RankFour.AdjointE8
