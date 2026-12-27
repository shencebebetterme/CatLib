/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:45:01 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalFunctor
public import CatLib.CategoryTheory.Linear.OrthogonalProduct
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Restricting degree-preserving equivalences of orthogonal sums

A degree-preserving equivalence of orthogonal sums is the fold of a
family of equivalences. Essential surjectivity on a component requires
care because all zero objects are isomorphic, regardless of their tags.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrthogonalSum
open CategoryTheory Limits
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
universe u v w r s
variable {I : Type w} {D : I → Type u} [∀ i, Category.{v} (D i)] [∀ i, Preadditive (D i)]
    {E : I → Type r} [∀ i, Category.{s} (E i)] [∀ i, Preadditive (E i)]
    (F : OrthogonalSum D ⥤ OrthogonalSum E) (h : ∀ X, (F.obj X).degree = X.degree)
    (i : I)
include h

theorem lift_exists (x : D i) :
    ∃ y, (inclusion E i).obj y = F.obj ((inclusion D i).obj x) := by
  have p : (F.obj ((inclusion D i).obj x)).degree = i := h _
  generalize F.obj ((inclusion D i).obj x) = Y at *
  obtain ⟨j,y⟩ := Y
  change j = i at p
  subst j
  exact ⟨y,rfl⟩

/-- Restriction with strict equality after tagging. -/
def restrict : D i ⥤ E i where
  obj x := (lift_exists F h i x).choose
  map {x y} f := (fullyFaithful E i).preimage
    (eqToHom (lift_exists F h i x).choose_spec ≫ F.map ((inclusion D i).map f) ≫
      eqToHom (lift_exists F h i y).choose_spec.symm)
  map_id x := by
    apply (inclusion E i).map_injective
    simp
  map_comp f g := by
    apply (inclusion E i).map_injective
    simp

theorem restrict_comp : restrict F h i ⋙ inclusion E i = inclusion D i ⋙ F := by
  refine CategoryTheory.Functor.ext (fun x => (lift_exists F h i x).choose_spec) fun x y f => ?_
  simp only [Functor.comp_map,restrict,Functor.FullyFaithful.map_preimage]

variable [F.Additive]
instance : (restrict F h i).Additive where
  map_add := by
    intros
    apply (inclusion E i).map_injective
    have : (restrict F h i ⋙ inclusion E i).Additive := by rw [restrict_comp]; infer_instance
    simp only [← Functor.comp_map, Functor.map_add]

instance (k : Type*) [Semiring k] [∀ i, Linear k (D i)] [∀ i, Linear k (E i)] [F.Linear k] :
    (restrict F h i).Linear k where
  map_smul := by
    intros
    apply (inclusion E i).map_injective
    have : (restrict F h i ⋙ inclusion E i).Linear k := by rw [restrict_comp]; infer_instance
    simp only [← Functor.comp_map, Functor.map_smul]

theorem fold_restrict : fold (fun i => restrict F h i ⋙ inclusion E i) = F := by
  refine CategoryTheory.Functor.ext (fun x => (lift_exists F h x.degree x.obj).choose_spec)
    fun x y f => ?_
  induction f using hom_induction with
  | zero => simp
  | single i f =>
    rw [fold_map]
    simp only [Functor.comp_map,restrict,Functor.FullyFaithful.map_preimage]

instance [F.IsEquivalence] [∀ i, HasZeroObject (D i)] :
    (restrict F h i).IsEquivalence := by
  have ff : (restrict F h i).FullyFaithful := by
    apply CategoryTheory.Functor.FullyFaithful.ofCompFaithful (G := inclusion E i)
    rw [restrict_comp]
    exact .ofFullyFaithful _
  refine ⟨ff.faithful,ff.full,⟨fun y => ?_⟩⟩
  obtain ⟨⟨j,x⟩,⟨e⟩⟩ := Functor.EssSurj.mem_essImage F ((inclusion E i).obj y)
  by_cases t : j = i
  · subst j
    refine ⟨x,⟨(fullyFaithful E i).preimageIso ?_⟩⟩
    change (restrict F h i ⋙ inclusion E i).obj x ≅ _
    rw [restrict_comp]
    exact e
  · have z : IsZero ((inclusion E i).obj y) := by
      rw [IsZero.iff_id_eq_zero, ← e.inv_hom_id,orthogonal e.hom,comp_zero]
      rw [h]
      exact t
    exact ⟨0,⟨(fullyFaithful E i).preimageIso (((restrict F h i ⋙ inclusion E i).map_isZero
      (isZero_zero _)).iso z)⟩⟩

end CatLib.OrthogonalSum
