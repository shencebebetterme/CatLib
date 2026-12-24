/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:22:11 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportProjection
public import CatLib.CategoryTheory.ProjectionBiproduct
public import CatLib.TensorCategory.Equivariantization.OrbitLabels
public import CatLib.GroupTheory.CosetPairs

/-! # Equivariant summands of a tensor product

Burciu–Natale, Lemma 3.3 and Corollary 3.4. The isotypic projections are
permuted by the action. Summing over any invariant set of label pairs
therefore gives an endomorphism in the equivariantization. For the diagonal
orbits this splits the tensor product into its double-coset summands.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory Limits MonoidalCategory EquivariantObject Semisimple
open Functor.OplaxMonoidal
open scoped Classical
attribute [local instance] Fintype.ofFinite Abelian.hasFiniteBiproducts CosetPair.finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] {Y Z : C} [Simple Y] [Simple Z] {B D : EquivariantObject G C}
  (s : Supports (orbitLabel (G := G) Y) B.obj)
  (t : Supports (orbitLabel (G := G) Z) D.obj)

/-- The comparison `B.u g` sends the image of the translated projector
to the isotypic summand indexed by the translated coset. -/
theorem orbit_projection_comm (g : G) (i : G ⧸ simpleStabilizer G Y) :
    (act C g).map (s.projection i) ≫ (B.u g).hom =
      (B.u g).hom ≫ s.projection (g • i) := by
  apply s.map_ext (act C g)
  intro j a
  let e := orbitLabelMove g j
  let b := e.inv ≫ (act C g).map a ≫ (B.u g).hom
  have h : (act C g).map a ≫ (B.u g).hom = e.hom ≫ b := by simp [b]
  rw [← Category.assoc, ← Functor.map_comp, s.comp_projection,
    ← Category.assoc ((act C g).map a), h, Category.assoc, s.comp_projection]
  by_cases eq : j = i
  · subst j
    simp only [ite_true, h]
  · have ne : g • j ≠ g • i := fun h => eq (MulAction.injective g h)
    rw [ite_eq_right eq, ite_eq_right ne, Functor.map_zero, zero_comp, comp_zero]

variable [MonoidalCategory C] [MonoidalGroupAction G C] [MonoidalPreadditive C] [Finite G]

/-- Lemma 3.3 as an explicit equivariant projection associated to any
invariant subset of the product of the two coset spaces. -/
def orbitProjection (P : LabelPairs G Y Z → Prop) (inv : ∀ g : G, ∀ i, P (g • i) ↔ P i) :
    B ⊗ D ⟶ B ⊗ D where
  hom := s.pairProjection t P
  comm g := by
    symm
    change (act C g).map (s.pairProjection t P) ≫
        (δ (act C g) _ _ ≫ ((B.u g).hom ⊗ₘ (D.u g).hom)) =
      (δ (act C g) _ _ ≫ ((B.u g).hom ⊗ₘ (D.u g).hom)) ≫ s.pairProjection t P
    rw [Supports.pairProjection, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    apply Fintype.sum_equiv (MulAction.toPerm g)
    intro i
    change _ = _ ≫ (if P (g • i) then s.projection (g • i.1) ⊗ₘ t.projection (g • i.2) else 0)
    rw [if_congr (inv g i) rfl rfl]
    split_ifs
    · rw [← δ_natural_assoc, Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, orbit_projection_comm (B := B),
        orbit_projection_comm (B := D)]
    · rw [Functor.map_zero, zero_comp, comp_zero]

theorem comp_orbitProjection (P : LabelPairs G Y Z → Prop)
    (inv : ∀ g : G, ∀ i, P (g • i) ↔ P i) (i : G ⧸ simpleStabilizer G Y)
    (j : G ⧸ simpleStabilizer G Z) (a : orbitLabel Y i ⟶ B.obj) (b : orbitLabel Z j ⟶ D.obj) :
    (a ⊗ₘ b) ≫ (orbitProjection (B := B) (D := D) s t P inv).hom =
      if P (i, j) then a ⊗ₘ b else 0 :=
  s.comp_pairProjection t P i j a b

include s t in
/-- Split the equivariant tensor product along the fibers of an invariant
map of label pairs. Each component is characterized by its effect on
tensor products of the two multiplicity spaces. -/
theorem exists_orbit_decomposition {I : Type*} [Fintype I] (r : LabelPairs G Y Z → I)
    (hr : ∀ g : G, ∀ i, r (g • i) = r i) :
    ∃ (M : I → EquivariantObject G C) (e : B ⊗ D ≅ ⨁ M),
      ∀ l i j (a : orbitLabel Y i ⟶ B.obj) (b : orbitLabel Z j ⟶ D.obj),
        (a ⊗ₘ b) ≫ (e.hom ≫ biproduct.π M l ≫ biproduct.ι M l ≫ e.inv).hom =
          if r (i, j) = l then a ⊗ₘ b else 0 := by
  let p (l : I) : B ⊗ D ⟶ B ⊗ D := orbitProjection s t
    (fun x => r x = l) (by intro g x; rw [hr])
  have comp (l : I) (i : G ⧸ simpleStabilizer G Y) (j : G ⧸ simpleStabilizer G Z)
      (a : orbitLabel Y i ⟶ B.obj) (b : orbitLabel Z j ⟶ D.obj) :
      (a ⊗ₘ b) ≫ (p l).hom = if r (i,j) = l then a ⊗ₘ b else 0 :=
    s.comp_pairProjection t (fun x => r x = l) i j a b
  have idem (l : I) : p l ≫ p l = p l := by
    apply EquivariantObject.Hom.ext
    apply s.tensor_ext t
    intro i j a b
    rw [comp_hom, ← Category.assoc, comp]
    split_ifs with h
    · rw [comp, ite_eq_left h]
    · rw [zero_comp]
  have off (l m : I) (ne : l ≠ m) : p l ≫ p m = 0 := by
    apply EquivariantObject.Hom.ext
    apply s.tensor_ext t
    intro i j a b
    rw [comp_hom, ← Category.assoc, comp, zero_hom, comp_zero]
    split_ifs with h
    · rw [comp, ite_eq_right (h ▸ ne)]
    · rw [zero_comp]
  have total : ∑ l, p l = 𝟙 _ := by
    apply (forget G C).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    apply s.tensor_ext t
    intro i j a b
    simp [Preadditive.comp_sum, comp]
    exact (Category.comp_id (a ⊗ₘ b)).symm
  obtain ⟨M, e, he⟩ := exists_biproduct_of_projections p idem off total
  exact ⟨M, e, fun l i j a b => by rw [he, comp]⟩

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C] [Simple B] [Simple D]
  {p : Y ⟶ B.obj} {q : Z ⟶ D.obj}

include k in
/-- Corollary 3.4. The summands are equivariant objects. Their projections
keep exactly the tensors from pairs whose relative element has the given
double coset. -/
theorem doubleCoset_decomposition (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (M : DoubleCoset.Quotient (simpleStabilizer G Y : Set G)
          (simpleStabilizer G Z) → EquivariantObject G C) (e : B ⊗ D ≅ ⨁ M),
      ∀ d i j (a : orbitLabel Y i ⟶ B.obj) (b : orbitLabel Z j ⟶ D.obj),
        (a ⊗ₘ b) ≫ (e.hom ≫ biproduct.π M d ≫ biproduct.ι M d ≫ e.inv).hom =
          if CosetPair.relative (i, j) = d then a ⊗ₘ b else 0 :=
  exists_orbit_decomposition (B := B) (D := D) (orbitLabel_supports k (B := B) hp)
    (orbitLabel_supports k (B := D) hq) CosetPair.relative CosetPair.relative_smul

end CatLib.CategoricalGroupAction
