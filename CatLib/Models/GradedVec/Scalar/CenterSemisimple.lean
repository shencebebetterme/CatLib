/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Semisimplicity of the Drinfeld centre of graded vector spaces.
-/
public import CatLib.TensorCategory.Center.Fusion.Laws
public import CatLib.Models.GradedVec.Scalar.Fusion
public import CatLib.TensorCategory.TC.Cells
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # When is the Drinfeld centre of `Vec_G` semisimple? -/

open CategoryTheory MonoidalCategory

universe v u

namespace CatLib.TensorCategory

namespace CenterTwist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

variable {X : C} (N : X ⟶ X)

end CenterTwist

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-! ### Trivially graded objects and the exchange of factors -/

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The degree derivation -/

section Derivation

variable (χ : G → k)

end Derivation

/-! ### The nilpotent endomorphism of the plane -/

/-! ### The invariant line -/

/-! ### The unipotent half-braiding and its object of the centre -/

section Unipotent

variable (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h)

end Unipotent

/-! ### Semisimplicity of the centre when the order of the group is invertible -/

section Fusion

open CategoryTheory.Limits

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- There are no non-zero morphisms between one-dimensional objects of distinct degrees. -/
theorem homOrthogonal_single : HomOrthogonal (fun g : G => single k ω g) := by
  intro g h hgh
  exact ⟨fun f f' => (single_hom_eq_zero hgh f).trans (single_hom_eq_zero hgh f').symm⟩

/-- Every object is the direct sum of the one-dimensional objects of the degrees of its basis
vectors, as a decomposition over the family `δ_g`. -/
noncomputable def decompositionSingle (X : VecG k ω) :
    CategoryTheory.Semisimple.Decomposition (fun g : G => single k ω g) X where
  n := Fintype.card X.ι
  idx j := X.deg ((Fintype.equivFin X.ι).symm j)
  ι j := incl X ((Fintype.equivFin X.ι).symm j)
  π j := proj X ((Fintype.equivFin X.ι).symm j)
  ι_π j := incl_proj X _
  ι_π_ne j j' h := incl_proj_of_ne X (fun e => h ((Fintype.equivFin X.ι).symm.injective e))
  total := by
    rw [← proj_incl_total X]
    exact Fintype.sum_equiv (Fintype.equivFin X.ι).symm _ _ (fun _ => rfl)

/-- The one-dimensional objects `δ_g` form a split semisimple family. -/
theorem isSplitSemisimple_single :
    CenterInduction.IsSplitSemisimple k (fun g : G => single k ω g) where
  orth := homOrthogonal_single
  scalar _ f := ⟨_, single_hom_eq_smul_id f⟩
  decomp Z := ⟨decompositionSingle Z⟩

/-- The left trace of the identity of `δ_g`, for the two dualities of the rigid structure. -/
theorem leftTrace_single (g : G) :
    @Pivotal.leftTrace _ _ _ (single k ω g) (dual (single k ω g)) (instExactPairing _)
        (exactPairingLeft _) (𝟙 _) =
      (evScalar ω g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  change coevL (single k ω g) ≫ dual (single k ω g) ◁ 𝟙 (single k ω g) ≫ ev (single k ω g) = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  apply hom_ext
  intro i j
  cases i
  cases j
  rw [mat_comp_apply]
  change ∑ p : PUnit × PUnit, mat (coevL (single k ω g)) PUnit.unit p *
    mat (ev (single k ω g)) p PUnit.unit = _
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    mat_coevL, mat_ev, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  exact (mat_smul_id_single (ω := ω) 1 _).symm

/-- The right trace of the identity of `δ_g`, for the two dualities of the rigid structure. -/
theorem rightTrace_single (g : G) :
    @Pivotal.rightTrace _ _ _ (single k ω g) (dual (single k ω g)) (instExactPairing _)
        (exactPairingLeft _) (𝟙 _) =
      (evLScalar ω g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  change coev (single k ω g) ≫ 𝟙 (single k ω g) ▷ dual (single k ω g) ≫ evL (single k ω g) = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  apply hom_ext
  intro i j
  cases i
  cases j
  rw [mat_comp_apply]
  change ∑ p : PUnit × PUnit, mat (coev (single k ω g)) PUnit.unit p *
    mat (evL (single k ω g)) p PUnit.unit = _
  rw [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
    mat_coev, mat_evL, ite_eq_left rfl, ite_eq_left rfl, one_mul]
  exact (mat_smul_id_single (ω := ω) 1 _).symm

/-- The left and the right dimension of `δ_g` are inverse to each other. -/
theorem evScalar_mul_evLScalar (g : G) : evScalar ω g * evLScalar ω g = 1 := by
  have h := inv_mul_evLScalar (ω := ω) g
  have e : evScalar ω g * evLScalar ω g =
      ((ω.1 1 1 g)⁻¹ * (ω.1 g 1 1)⁻¹) * ((ω.1 g g⁻¹ g)⁻¹ * evLScalar ω g) := by
    unfold evScalar
    ac_rfl
  rw [e, h, mul_assoc, inv_mul_cancel_left, inv_mul_cancel]

/-- Idempotents split in `Vec_G^ω` for a finite group `G`. -/
theorem isIdempotentComplete [Finite G] : IsIdempotentComplete (VecG k ω) := by
  obtain ⟨a, -⟩ := (isFusion (k := k) (ω := ω)).abelian
  infer_instance

/-- For a finite group `G` whose order is not zero in the field `k`, the Drinfeld centre of
`Vec_G^ω` is a fusion category, for every 3-cocycle `ω`. -/
theorem isFusion_drinfeldCenter [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    AdmitsFusion k (Center (VecG k ω)) := by
  have hIC : IsIdempotentComplete (VecG k ω) := isIdempotentComplete
  let X : G → VecG k ω := fun g => single k ω g
  let X' : G → VecG k ω := fun g => dual (single k ω g)
  let e1 : ∀ g, ExactPairing (X g) (X' g) := fun g => instExactPairing _
  let e2 : ∀ g, ExactPairing (X' g) (X g) := fun g => exactPairingLeft _
  refine Center.isFusion_of_dim_ne_zero (X := X) X' isSplitSemisimple_single
    (fun g => id_single_ne_zero g) ⟨1, ⟨Iso.refl _⟩⟩ (fun g => (evScalar ω g : k))
    (fun g => (evLScalar ω g : k)) (fun g => leftTrace_single g) (fun g => rightTrace_single g)
    ?_ (fun A B => finite_hom A B) unit_end
  have h1 : ∀ g : G, (evScalar ω g : k) * (evLScalar ω g : k) = 1 := fun g => by
    rw [← Units.val_mul, evScalar_mul_evLScalar, Units.val_one]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact hG

end Fusion

end VecG

end CatLib.TensorCategory
