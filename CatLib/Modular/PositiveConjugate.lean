/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:29:05 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PositiveConjugate
public import CatLib.Modular.JointObstruction
public import CatLib.Modular.MatrixGalois

/-! # Testing a realizable matrix pair for a positive conjugate

From S and the vacuum, Verlinde inversion gives the multiplicities and
therefore the spectral dimensions. The minimal polynomial of the sum of
the vacuum row tests whether all of its entries can be made positive by
one automorphism. This test refers to the supplied realization, including
the ribbon signs.
-/

@[expose] public section
noncomputable section
namespace CatLib.RealizedMatrices
open CategoryTheory FusionCenter ModularDatum Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {n : ℕ} (A : RealizedMatrices n)

/-- The fusion table read by Verlinde inversion, with the given labels. -/
def fusionTable : FusionTable n := A.realized.multiplicities.choose

theorem multiplicity (i j k : Fin n) :
    matrixMultiplicity A.vacuum A.S i j k = (A.fusionTable i j k : ℂ) :=
  A.realized.multiplicities.choose_spec i j k

/-- Positivity of the unnormalized vacuum row. -/
def Positive : Prop := ∀ i, ∃ x : ℝ, 0 < x ∧ A.S A.vacuum i = (x : ℂ)

/-- A single field automorphism must work for the entire matrix pair. -/
def HasPositiveConjugate : Prop := ∃ σ, (A.conjugate σ).Positive

section Model
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (r : RibbonStructure C) (e : Fin n ≃ SimpleClass C)
    (hu : e A.vacuum = fusionUnitClass ℂ)
    (hs : ∀ i j, r.sMatrix ℂ (e i) (e j) = A.S i j)
include hu hs

theorem vacuum_dimension (i : Fin n) :
    A.S A.vacuum i = ribbonSimpleDimension r (e i) := by
  rw [← hs,hu]
  exact sMatrix_vacuum_over ℂ r (e i)

theorem positive_iff : A.Positive ↔ PositiveRibbon r := by
  rw [positiveRibbon_iff,e.surjective.forall]
  exact forall_congr' fun i => by rw [A.vacuum_dimension r e hu hs]

theorem hasPositiveConjugate_iff : A.HasPositiveConjugate ↔ r.HasPositiveConjugate := by
  apply exists_congr
  intro σ
  have v (i j) := (conjugate_sMatrix r σ (e i) (e j)).trans (congrArg σ (hs i j))
  let := FusionCategory.conjugate (C := C) σ
  let := BraidedFusionCategory.ofExisting ℂ C
  exact (A.conjugate σ).positive_iff r e hu v

theorem fusionTable_eq (hm : r.IsModular ℂ) : A.fusionTable = categoryTable ℂ e :=
  ((matrixMultiplicity_iff_table r hm e hu hs (Equiv.refl _) A.fusionTable).mp A.multiplicity).symm

end Model

/-- An exact criterion involving only the input S and the designated
unit. Neither a candidate automorphism nor a category is needed as
extra data. -/
theorem positive_conjugate_iff_root :
    A.HasPositiveConjugate ↔
      aeval (∑ i, (A.fusionTable.fpDim i : ℂ)) (minpoly ℤ (∑ i, A.S A.vacuum i)) = 0 := by
  obtain ⟨C,c,b,r,e,hm,hu,hs,_⟩ := A.realized
  let := Fintype.ofEquiv _ e
  rw [A.hasPositiveConjugate_iff r e hu hs,r.positive_conjugate_iff_root,
    ← Equiv.sum_comp e,← Equiv.sum_comp e (ribbonSimpleDimension r),
    A.fusionTable_eq r e hu hs hm]
  simp only [A.vacuum_dimension r e hu hs,categoryTable_fpDim]

theorem positive_relabel {B : RealizedMatrices n} (h : A.Relabels B) :
    A.Positive ↔ B.Positive := by
  obtain ⟨p,u,s,_⟩ := h
  unfold Positive
  rw [p.surjective.forall (p := fun i => ∃ x : ℝ, 0 < x ∧ B.S B.vacuum i = (x : ℂ))]
  exact forall_congr' fun i => by rw [s,u]

theorem positive_conjugate_relabel {B : RealizedMatrices n} (h : A.Relabels B) :
    A.HasPositiveConjugate ↔ B.HasPositiveConjugate := by
  obtain ⟨p,u,s,t⟩ := h
  exact exists_congr fun σ => (A.conjugate σ).positive_relabel (B := B.conjugate σ)
    ⟨p,u,fun i j => congrArg σ (s i j),fun i => congrArg σ (t i)⟩

theorem positive_conjugate_conjugate (σ : ℂ ≃+* ℂ) :
    (A.conjugate σ).HasPositiveConjugate ↔ A.HasPositiveConjugate := by
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨σ.trans τ,h⟩
  · rintro ⟨τ,h⟩
    refine ⟨σ.symm.trans τ,?_⟩
    change (A.conjugate (σ.trans (σ.symm.trans τ))).Positive
    rwa [show σ.trans (σ.symm.trans τ) = τ by ext x; simp]

/-- A rational negative dimension persists under every conjugation. -/
theorem no_positive_of_neg_one (i : Fin n) (h : A.S A.vacuum i = -1) :
    ¬ A.HasPositiveConjugate := by
  rintro ⟨σ,p⟩
  obtain ⟨x,hx,e⟩ := p i
  change σ (A.S A.vacuum i) = x at e
  rw [h,map_neg,map_one] at e
  have u := congrArg Complex.re e
  simp only [Complex.neg_re,Complex.one_re,Complex.ofReal_re] at u
  linarith

end CatLib.RealizedMatrices
