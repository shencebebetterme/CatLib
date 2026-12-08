module

public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The Gram matrix of restriction along a linear left adjoint

For a functor between fusion categories, multiplicities in its right adjoint
are the transpose of restriction multiplicities. Composition gives the Gram
matrix used for central induction in Section 3 of the rank-two paper.
-/

@[expose] public section
noncomputable section

namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.Limits
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsFusionCategory k C]
  {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D]
  [MonoidalPreadditive D] [IsFusionCategory k D] [Fintype (SimpleClass D)]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The multiplicity of a target simple in the image of a source simple. -/
def restrictionCoeff (F : D ⥤ C) (i : SimpleClass C) (b : SimpleClass D) : ℕ :=
  Module.finrank k (i.rep ⟶ F.obj b.rep)

/-- Apply an additive functor to a simple decomposition and count maps out of `Z`. -/
theorem hom_finrank_image (F : D ⥤ C) [F.Additive] (Z : C) (A : D) :
    Module.finrank k (Z ⟶ F.obj A) =
      ∑ b : SimpleClass D, Module.finrank k (b.rep ⟶ A) * Module.finrank k (Z ⟶ F.obj b.rep) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) A
  let (j : Fin n) : Simple (V j) := hV j
  have count (b : SimpleClass D) :
      Module.finrank k (b.rep ⟶ A) = ∑ j, if b = SimpleClass.of (V j) then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 D) b.rep).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change Module.finrank k (b.rep ⟶ V j) = _
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  have mapped := F.mapIso e ≪≫ F.mapBiproduct V
  rw [((Linear.homCongr k (Iso.refl Z) mapped).trans
    (homBiproductLinearEquiv k Z (F.obj ∘ V))).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [count, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Linear.homCongr k (Iso.refl Z) (F.mapIso (SimpleClass.repOfIso (V j))).symm).finrank_eq

/-- Linearity of the left adjoint makes the inverse Hom bijection linear via the counit. -/
def adjointHomLinearEquiv {F : D ⥤ C} {I : C ⥤ D} [F.Additive] [F.Linear k]
    (adj : F ⊣ I) (b : D) (Y : C) : (b ⟶ I.obj Y) ≃ₗ[k] (F.obj b ⟶ Y) where
  toAddEquiv := (adj.homAddEquiv b Y).symm
  map_smul' r f := by
    simp [Adjunction.homEquiv_counit]

omit [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D]
  [Fintype (SimpleClass D)] in
theorem adjoint_multiplicity {F : D ⥤ C} {I : C ⥤ D} [F.Additive] [F.Linear k]
    (adj : F ⊣ I) (i : SimpleClass C) (b : SimpleClass D) :
    Module.finrank k (b.rep ⟶ I.obj i.rep) = restrictionCoeff k F i b :=
  (adjointHomLinearEquiv k adj b.rep i.rep).finrank_eq.trans
    (simple_hom_finrank_swap k i.rep (F.obj b.rep)).symm

/-- The entry at (i,j) of the restriction Gram matrix counts copies of i in FI(j). -/
theorem adjoint_gram {F : D ⥤ C} {I : C ⥤ D} [F.Additive] [F.Linear k]
    (adj : F ⊣ I) (i j : SimpleClass C) :
    ∑ b, restrictionCoeff k F i b * restrictionCoeff k F j b =
      Module.finrank k (i.rep ⟶ F.obj (I.obj j.rep)) := by
  rw [hom_finrank_image k F i.rep (I.obj j.rep)]
  simp_rw [adjoint_multiplicity k adj]
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

end CatLib.FusionCenter
