/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:21:01 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurTensor
public import CatLib.CategoryTheory.Linear.MatrixTensor

/-! # Schur generators in the additive completion

The singleton matrices on the generators resolve identities on arbitrary
finite matrices. The construction permits a small source category even
when the category of multiplicity spaces is large.
-/

@[expose] public section
noncomputable section
namespace CatLib.SchurGenerators
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k I C : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    (d : SchurGenerators k I C)
local notation "J" => Mat_.embedding C

/-- A generating family in the matrix category. -/
def matrices : SchurGenerators k I (Mat_ C) where
  obj i := (J).obj (d.obj i)
  scalars i := (bijective_algebraMap_end_map_iff k (J)
    (Functor.FullyFaithful.ofFullyFaithful (J)) _).mpr (d.scalars i)
  orthogonal {i j} ne f := by
    obtain ⟨g,rfl⟩ := (J).map_surjective f
    rw [d.orthogonal ne g, Functor.map_zero]
  generate M := by
    choose n a p q e using fun i => d.generate (M.X i)
    let T := Σ i, Fin (n i)
    let b := (Fintype.equivFin T).symm
    let X i := (J).obj (M.X i)
    let E := Mat_.isoBiproductEmbedding M
    let A (t : T) := a t.1 t.2
    let P (t : T) : M ⟶ (J).obj (d.obj (A t)) :=
      E.hom ≫ biproduct.π X t.1 ≫ (J).map (p t.1 t.2)
    let Q (t : T) : (J).obj (d.obj (A t)) ⟶ M :=
      (J).map (q t.1 t.2) ≫ biproduct.ι X t.1 ≫ E.inv
    refine ⟨_, A ∘ b, fun i => P (b i), fun i => Q (b i), ?_⟩
    change ∑ i, P (b i) ≫ Q (b i) = 𝟙 M
    rw [b.sum_comp (fun t => P t ≫ Q t)]
    have ht (i : M.ι) : ∑ j, P ⟨i,j⟩ ≫ Q ⟨i,j⟩ =
        E.hom ≫ (biproduct.π X i ≫ biproduct.ι X i) ≫ E.inv := by
      simp only [P,Q,Category.assoc,← (J).map_comp_assoc,← Preadditive.comp_sum,
        ← Preadditive.sum_comp, ← (J).map_sum, e]
      rw [(J).map_id, Category.id_comp]
    rw [Fintype.sum_sigma]
    simp_rw [ht]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total,
      Category.id_comp, Iso.hom_inv_id]


variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {D : Type*} [Category* D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    {F : C ⥤ D} (G : Mat_ C ⥤ D) [G.Additive] [G.Linear k] (e : Mat_.embedding C ⋙ G ≅ F)

/-- Extend the binary comparison of a functor to arbitrary finite matrices. -/
def matrixTensorComparison (t : curriedTensorPre F ≅ curriedTensorPost F) :
    curriedTensorPre G ≅ curriedTensorPost G :=
  d.matrices.tensorComparison G fun i j =>
    tensorIso (e.app (d.obj i)) (e.app (d.obj j)) ≪≫
      (t.app (d.obj i)).app (d.obj j) ≪≫
      (e.symm.app (d.obj i ⊗ d.obj j)) ≪≫
      G.mapIso (AdditiveEnvelope.singletonTensorIso _ _).symm

end CatLib.SchurGenerators
