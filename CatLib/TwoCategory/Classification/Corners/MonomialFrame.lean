/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The matrix units on the diagonal of monomial matrices.
-/
public import CatLib.TwoCategory.Classification.Corners.MonomialCentral
public import CatLib.TwoCategory.Classification.Corners.Regular
public import CatLib.TwoCategory.Classification.Corners.Split

@[expose] public section
open CatLib
/-!
# The frame of monomial matrices

## Main results

* `CatLib.HigherCategory.MultifusionClassification.isDecomposed_monomial`: the matrix units on the
  diagonal are the projections to the simple summands of the unit.
* `CatLib.HigherCategory.MultifusionClassification.exists_obj_part_monomial`: every matrix lies in a
  corner.
-/

universe w u v₁ u₁

open CategoryTheory CatLib.TwoCategory CatLib.TensorCategory MonoidalCategory

namespace CatLib.HigherCategory.MultifusionClassification

open GrayCategories Monomial

section

variable {C : Type*} [Category C] [Preadditive C] {X Y : C} {p q : Prop} [Decidable p] [Decidable q]

/-- A composite with a morphism that is the identity or zero. -/
private theorem ite_id_comp (f : X ⟶ Y) : (if p then 𝟙 X else 0) ≫ f = if p then f else 0 := by
  split_ifs
  · exact Category.id_comp f
  · exact Limits.zero_comp

/-- A morphism that is the identity or zero is idempotent. -/
private theorem ite_id_comp_self :
    (if p then 𝟙 X else 0) ≫ (if p then 𝟙 X else 0) = if p then 𝟙 X else 0 := by
  rw [ite_id_comp]
  split_ifs <;> rfl

/-- Morphisms that are the identity or zero, but not both the identity, are orthogonal. -/
private theorem ite_id_comp_ite (h : ¬ (p ∧ q)) :
    (if p then 𝟙 X else 0) ≫ (if q then 𝟙 X else 0) = 0 := by
  rw [ite_id_comp]
  split_ifs with h₁ h₂
  · exact (h ⟨h₁, h₂⟩).elim
  · rfl
  · rfl

end

/-- The matrix units on the diagonal are the projections to the simple summands of the unit. -/
theorem isDecomposed_monomial {k : Type u} [Field k] [CharZero k] {n : ℕ}
    {S : Submonoid (Function.End (Fin (n + 1)))}
    {X : CentralCat.{u, u} k (Fin (n + 1)) (VecG.superVec k)}
    (hX : ∀ i, AdmitsFusion k (X.toGrayCat.EndUnit i)) : ((monomial S).obj X).IsDecomposed where
  idempotent i := congrArg (twoHom (σ := 1)) (funext fun l => ite_id_comp_self)
  orthogonal {i j} h := congrArg (twoHom (σ := 1)) (funext fun l =>
    ite_id_comp_ite fun h' => h (h'.1.symm.trans h'.2))
  sum_eq := by
    let t := AddMonoidHom.mk' (twoHom (S := S) (D := X.toGrayCat) (σ := 1)
      (f := fun l => 𝟙 (X.toGrayCat.unit l)) (g := fun l => 𝟙 (X.toGrayCat.unit l))) fun _ _ => rfl
    let δ (i l : Fin (n + 1)) : 𝟙 (X.toGrayCat.unit l) ⟶ 𝟙 (X.toGrayCat.unit l) :=
      if l = i then 𝟙 _ else 0
    exact (map_sum t δ Finset.univ).symm.trans (congrArg t (funext fun l =>
      (Finset.sum_apply l Finset.univ δ).trans ((Finset.sum_ite_eq Finset.univ l fun _ => 𝟙 _).trans
        (ite_eq_left (Finset.mem_univ l)))))
  minimal i a := by
    obtain ⟨c, hc⟩ := (AdmitsTensor.unit_scalars (C := X.toGrayCat.EndUnit i) (k := k)).2 (End.of (a i))
    refine ⟨c, congrArg (twoHom (σ := 1)) (funext fun l => (ite_id_comp _).trans ?_)⟩
    change _ = c • if l = i then 𝟙 (𝟙 (X.toGrayCat.unit l)) else 0
    split_ifs with h
    · subst h
      exact congrArg End.asHom (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))
    · exact (smul_zero (M := k) (A := 𝟙 (X.toGrayCat.unit l) ⟶ 𝟙 (X.toGrayCat.unit l)) c).symm
  ne_zero i h := by
    have h₁ : (if i = i then 𝟙 (𝟙 (X.toGrayCat.unit i)) else 0) = 0 := congrFun h i
    rw [ite_eq_left rfl] at h₁
    exact zero_ne_one ((AdmitsTensor.unit_scalars (C := X.toGrayCat.EndUnit i) (k := k)).1 ((map_zero _).trans ((congrArg End.of h₁).symm.trans
      (map_one (algebraMap k (End (𝟙_ (X.toGrayCat.EndUnit i))))).symm)))

/-- Every matrix lies in a corner. -/
theorem exists_obj_part_monomial {k : Type w} [Field k] {ι : Type} [Finite ι] [DecidableEq ι]
    {S : Submonoid (Function.End ι)} (hS : IsRegular S) {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X : CentralCat.{w, u} k ι E} (x : ((monomial S).obj X).toCentralCat.toGrayCat.hom 0 0)
    (i : ι) : ∃ j, ((monomial S).obj X).part.obj (i := i) (j := j) x := by
  let D := X.toGrayCat
  refine ⟨x.1.1 i, Cells.cell_of_cell (cell_twoHom (σ := x.1) fun l => ?_)⟩
  change GrayCategories.cell (((D.right (x.2 l)).map _ _).map
      (if l = i then 𝟙 (𝟙 (D.unit l)) else 0)) =
    GrayCategories.cell (((D.left (x.2 l)).map _ _).map
      (if x.1.1 l = x.1.1 i then 𝟙 (𝟙 (D.unit (x.1.1 l))) else 0))
  have h : x.1.1 l = x.1.1 i ↔ l = i := (hS.bijective x.1).1.eq_iff
  simp only [h]
  split_ifs
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, (D.right (x.2 l)).map_id,
      (D.left (x.2 l)).map_id, D.unit_tensor, D.tensor_unit]
  · rw [twoFun_map_zero, twoFun_map_zero, (D.right (x.2 l)).map_id, (D.left (x.2 l)).map_id,
      D.unit_tensor, D.tensor_unit]

end CatLib.HigherCategory.MultifusionClassification
