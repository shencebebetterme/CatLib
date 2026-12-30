/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:14:27 +08:00
-/
module

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import CatLib.CategoryTheory.Linear.MatrixBraiding

/-! # Tensor functors on finite families

For an additive tensor functor `F` the tensorator on matrices is diagonal, with entries
`μ F (M.X i) (N.X j)`. Its coherence and braiding equations hold entry by entry.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
namespace CatLib.AdditiveEnvelope
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe v u u'
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive]

instance : F.mapMat_.Additive where
  map_add {_ _} {f g} := by funext i j; exact F.map_add (f := f i j) (g := g i j)

instance (k : Type*) [Semiring k] [Linear k C] [Linear k D] [F.Linear k] :
    F.mapMat_.Linear k where
  map_smul f a := by funext i j; exact F.map_smul a (f i j)

theorem map_reindex {M N : Mat_ C} (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) :
    F.mapMat_.map (reindexMap e f) = reindexMap (M := F.mapMat_.obj M)
      (N := F.mapMat_.obj N) e (fun i => F.map (f i)) := by
  funext i j
  change F.map (reindexMap e f i j) = _
  by_cases h : e i = j
  · subst j
    rw [reindexMap_apply]
    exact (reindexMap_apply (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e (fun i => F.map (f i)) i).symm
  · rw [reindexMap_ne e f h, F.map_zero]
    exact (reindexMap_ne (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) e (fun i => F.map (f i)) h).symm

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C]
  [MonoidalPreadditive D]

section
variable [F.Monoidal]

/-- The diagonal comparison between `F(M) ⊗ F(N)` and `F(M ⊗ N)`. -/
def mapTensorIso (M N : Mat_ C) :
    F.mapMat_.obj M ⊗ F.mapMat_.obj N ≅ F.mapMat_.obj (M ⊗ N) :=
  reindexIso (Equiv.refl (M.ι × N.ι)) (fun i => Functor.Monoidal.μIso F (M.X i.1) (N.X i.2))

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem mapTensorIso_hom (M N : Mat_ C) :
    (mapTensorIso F M N).hom =
      reindexMap (M := F.mapMat_.obj M ⊗ F.mapMat_.obj N)
        (N := F.mapMat_.obj (M ⊗ N)) (Equiv.refl (M.ι × N.ι))
        (fun i => μ F (M.X i.1) (N.X i.2)) := rfl

/-- The comparison on the one-term tensor unit. -/
def mapUnitIso : 𝟙_ (Mat_ D) ≅ F.mapMat_.obj (𝟙_ (Mat_ C)) :=
  reindexIso (Equiv.refl PUnit) (fun _ => Functor.Monoidal.εIso F)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem mapUnitIso_hom :
    (mapUnitIso F).hom =
      reindexMap (M := 𝟙_ (Mat_ D)) (N := F.mapMat_.obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ => ε F) := rfl

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem map_tensor_natural {M N P Q : Mat_ C} (f : M ⟶ N) (g : P ⟶ Q) :
    (F.mapMat_.map f ⊗ₘ F.mapMat_.map g) ≫ (mapTensorIso F N Q).hom =
      (mapTensorIso F M P).hom ≫ F.mapMat_.map (f ⊗ₘ g) := by
  funext ⟨i,j⟩ ⟨a,b⟩
  have h := comp_reindexMap_apply (F.mapMat_.map f ⊗ₘ F.mapMat_.map g)
    (K := F.mapMat_.obj (N ⊗ Q)) (Equiv.refl (N.ι × Q.ι))
    (fun t => μ F (N.X t.1) (Q.X t.2)) (i,j) (a,b)
  have e := reindexMap_comp_apply (M := F.mapMat_.obj M ⊗ F.mapMat_.obj P)
    (N := F.mapMat_.obj (M ⊗ P)) (Equiv.refl (M.ι × P.ι))
    (fun t => μ F (M.X t.1) (P.X t.2)) (F.mapMat_.map (f ⊗ₘ g)) (i,j) (a,b)
  exact h.trans ((μ_natural F (f i a) (g j b)).trans e.symm)

instance : F.mapMat_.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := mapUnitIso F
  μIso := mapTensorIso F
  μIso_hom_natural_left := fun f X => by
    have h := map_tensor_natural F f (𝟙 X)
    erw [F.mapMat_.map_id, tensorHom_id, tensorHom_id] at h
    exact h
  μIso_hom_natural_right := fun X f => by
    have h := map_tensor_natural F (𝟙 X) f
    erw [F.mapMat_.map_id, id_tensorHom, id_tensorHom] at h
    exact h
  associativity := fun X Y Z => by
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_eq, mapTensorIso_hom,
      associator_hom, map_reindex, id_eq_reindex, kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun _ => rfl) (fun i => ?_)
    rcases i with ⟨⟨i,j⟩,l⟩
    rw [eqToHom_refl, Category.comp_id]
    simpa only [tensorHom_id, id_tensorHom] using! associativity F (X.X i) (Y.X j) (Z.X l)
  left_unitality := fun X => by
    simp only [← tensorHom_id, tensorHom_eq, mapTensorIso_hom, mapUnitIso_hom, leftUnitor_hom,
      map_reindex, id_eq_reindex, kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun _ => rfl) (fun i => ?_)
    rw [eqToHom_refl, Category.comp_id]
    simpa only [tensorHom_id] using! left_unitality F (X.X i.2)
  right_unitality := fun X => by
    simp only [← id_tensorHom, tensorHom_eq, mapTensorIso_hom, mapUnitIso_hom, rightUnitor_hom,
      map_reindex, id_eq_reindex, kronecker_reindex, reindexMap_comp]
    refine reindexMap_congr (fun _ => rfl) (fun i => ?_)
    rw [eqToHom_refl, Category.comp_id]
    simpa only [id_tensorHom] using! right_unitality F (X.X i.1) }

end

variable [BraidedCategory C] [BraidedCategory D]

instance [F.Braided] : F.mapMat_.Braided where
  braided X Y := by
    change (mapTensorIso F X Y).hom ≫ F.mapMat_.map (β_ X Y).hom =
      (β_ _ _).hom ≫ (mapTensorIso F Y X).hom
    simp only [mapTensorIso_hom, braiding_matrix, map_reindex, reindexMap_comp]
    refine reindexMap_congr (fun _ => rfl) (fun i => ?_)
    rw [eqToHom_refl, Category.comp_id]
    exact Functor.LaxBraided.braided (F := F) (X.X i.1) (Y.X i.2)

end CatLib.AdditiveEnvelope
