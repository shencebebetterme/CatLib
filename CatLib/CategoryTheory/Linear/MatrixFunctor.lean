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
public import Mathlib.CategoryTheory.Retract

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
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category* D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive]

/-- The entrywise action on matrices, allowing different morphism universes.
For a common morphism universe it is definitionally `Functor.mapMat_`. -/
def map : Mat_ C ⥤ Mat_ D where
  obj M := ⟨M.ι,fun i => F.obj (M.X i)⟩
  map f i j := F.map (f i j)
  map_id M := by
    funext i j
    simp only [Mat_.id_apply]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  map_comp f g := by
    funext i j
    simp only [Mat_.comp_apply, Functor.map_sum, Functor.map_comp]

instance [F.Full] : (map F).Full where
  map_surjective {M N} f :=
    ⟨fun i j => F.preimage (f i j), by funext i j; exact F.map_preimage (f i j)⟩

instance [F.Faithful] : (map F).Faithful where
  map_injective {M N} {f g} h := by
    funext i j
    exact F.map_injective (congrFun (congrFun h i) j)

instance [F.EssSurj] : (map F).EssSurj where
  mem_essImage N := by
    let M : Mat_ C := ⟨N.ι,fun i => F.objPreimage (N.X i)⟩
    exact ⟨M,⟨reindexIso (M := (map F).obj M) (N := N) (Equiv.refl N.ι)
      (fun i => F.objObjPreimageIso _)⟩⟩

instance [F.IsEquivalence] : (map F).IsEquivalence where

instance : (map F).Additive where
  map_add {_ _} {f g} := by funext i j; exact F.map_add (f := f i j) (g := g i j)

instance (k : Type*) [Semiring k] [Linear k C] [Linear k D] [F.Linear k] :
    (map F).Linear k where
  map_smul f a := by funext i j; exact F.map_smul a (f i j)

theorem map_reindex {M N : Mat_ C} (e : M.ι → N.ι) (f : ∀ i, M.X i ⟶ N.X (e i)) :
    (map F).map (reindexMap e f) = reindexMap (M := (map F).obj M)
      (N := (map F).obj N) e (fun i => F.map (f i)) := by
  funext i j
  change F.map (reindexMap e f i j) = _
  by_cases h : e i = j
  · subst j
    rw [reindexMap_apply]
    exact (reindexMap_apply (M := (map F).obj M) (N := (map F).obj N) e (fun i => F.map (f i)) i).symm
  · rw [reindexMap_ne e f h, F.map_zero]
    exact (reindexMap_ne (M := (map F).obj M) (N := (map F).obj N) e (fun i => F.map (f i)) h).symm

/-- The square of singleton embeddings and the entrywise functor commutes. -/
def singletonSquare : Mat_.embedding C ⋙ (map F) ≅ F ⋙ Mat_.embedding D :=
  Iso.refl _

/-- Entrywise retractions give a retraction of matrices, without a bound
on the size of the Hom spaces. -/
theorem map_retracts (h : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) (N : Mat_ D) :
    ∃ M, Nonempty (Retract N ((map F).obj M)) := by
  choose X r using h
  let M : Mat_ C := ⟨N.ι,fun i => X (N.X i)⟩
  let p (i : N.ι) := (r (N.X i)).some
  refine ⟨M,⟨⟨reindexMap (M := N) (N := (map F).obj M) (fun i => i) (fun i => (p i).i),
    reindexMap (M := (map F).obj M) (N := N) (fun i => i) (fun i => (p i).r), ?_⟩⟩⟩
  rw [reindexMap_comp,id_eq_reindex]
  refine reindexMap_congr (fun _ => rfl) fun i => ?_
  rw [eqToHom_refl,Category.comp_id]
  exact (p i).retract

theorem map_full_iff : (map F).Full ↔ F.Full := by
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  let : (F ⋙ Mat_.embedding D).Full := Functor.Full.of_iso (singletonSquare F)
  exact Functor.Full.of_comp_faithful F (Mat_.embedding D)

theorem map_faithful_iff : (map F).Faithful ↔ F.Faithful := by
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  let : (F ⋙ Mat_.embedding D).Faithful := Functor.Faithful.of_iso (singletonSquare F)
  exact Functor.Faithful.of_comp F (Mat_.embedding D)

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C]
  [MonoidalPreadditive D]

section
variable [F.Monoidal]

/-- The diagonal comparison between `F(M) ⊗ F(N)` and `F(M ⊗ N)`. -/
def mapTensorIso (M N : Mat_ C) :
    (map F).obj M ⊗ (map F).obj N ≅ (map F).obj (M ⊗ N) :=
  reindexIso (Equiv.refl (M.ι × N.ι)) (fun i => Functor.Monoidal.μIso F (M.X i.1) (N.X i.2))

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem mapTensorIso_hom (M N : Mat_ C) :
    (mapTensorIso F M N).hom =
      reindexMap (M := (map F).obj M ⊗ (map F).obj N)
        (N := (map F).obj (M ⊗ N)) (Equiv.refl (M.ι × N.ι))
        (fun i => μ F (M.X i.1) (N.X i.2)) := rfl

/-- The comparison on the one-term tensor unit. -/
def mapUnitIso : 𝟙_ (Mat_ D) ≅ (map F).obj (𝟙_ (Mat_ C)) :=
  reindexIso (Equiv.refl PUnit) (fun _ => Functor.Monoidal.εIso F)

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem mapUnitIso_hom :
    (mapUnitIso F).hom =
      reindexMap (M := 𝟙_ (Mat_ D)) (N := (map F).obj (𝟙_ (Mat_ C)))
        (Equiv.refl PUnit) (fun _ => ε F) := rfl

omit [MonoidalPreadditive C] [MonoidalPreadditive D] in
theorem map_tensor_natural {M N P Q : Mat_ C} (f : M ⟶ N) (g : P ⟶ Q) :
    ((map F).map f ⊗ₘ (map F).map g) ≫ (mapTensorIso F N Q).hom =
      (mapTensorIso F M P).hom ≫ (map F).map (f ⊗ₘ g) := by
  funext ⟨i,j⟩ ⟨a,b⟩
  have h := comp_reindexMap_apply ((map F).map f ⊗ₘ (map F).map g)
    (K := (map F).obj (N ⊗ Q)) (Equiv.refl (N.ι × Q.ι))
    (fun t => μ F (N.X t.1) (Q.X t.2)) (i,j) (a,b)
  have e := reindexMap_comp_apply (M := (map F).obj M ⊗ (map F).obj P)
    (N := (map F).obj (M ⊗ P)) (Equiv.refl (M.ι × P.ι))
    (fun t => μ F (M.X t.1) (P.X t.2)) ((map F).map (f ⊗ₘ g)) (i,j) (a,b)
  exact h.trans ((μ_natural F (f i a) (g j b)).trans e.symm)

instance : (map F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := mapUnitIso F
  μIso := mapTensorIso F
  μIso_hom_natural_left := fun f X => by
    have h := map_tensor_natural F f (𝟙 X)
    erw [(map F).map_id, tensorHom_id, tensorHom_id] at h
    exact h
  μIso_hom_natural_right := fun X f => by
    have h := map_tensor_natural F (𝟙 X) f
    erw [(map F).map_id, id_tensorHom, id_tensorHom] at h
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

instance : (singletonSquare F).hom.IsMonoidal where
  unit := by
    rw [show (singletonSquare F).hom.app _ = 𝟙 _ from rfl, Category.comp_id]
    rw [comp_ε, comp_ε]
    change ε (map F) ≫ (map F).map (𝟙 _) = 𝟙 _ ≫ (Mat_.embedding D).map (ε F)
    erw [(map F).map_id, Category.comp_id,Category.id_comp]
    funext ⟨⟩ ⟨⟩
    exact reindexMap_apply (M := 𝟙_ (Mat_ D)) (N := (map F).obj (𝟙_ (Mat_ C)))
      (Equiv.refl PUnit) (fun _ => ε F) _
  tensor X Y := by
    change μ (Mat_.embedding C ⋙ (map F)) X Y ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (F ⋙ Mat_.embedding D) X Y
    rw [Category.comp_id,id_tensorHom_id,Category.id_comp,comp_μ,comp_μ]
    funext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
    let : Unique ((map F).obj ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y)).ι :=
      ⟨⟨(PUnit.unit,PUnit.unit)⟩,fun _ => rfl⟩
    let : Unique ((Mat_.embedding D).obj (F.obj X ⊗ F.obj Y)).ι := inferInstanceAs (Unique PUnit)
    rw [Mat_.comp_apply, Mat_.comp_apply, Fintype.sum_unique, Fintype.sum_unique]
    have h := reindexMap_apply (M := (map F).obj ((Mat_.embedding C).obj X) ⊗
        (map F).obj ((Mat_.embedding C).obj Y))
      (N := (map F).obj ((Mat_.embedding C).obj X ⊗ (Mat_.embedding C).obj Y))
      (Equiv.refl (PUnit × PUnit)) (fun _ => μ F X Y) (PUnit.unit,PUnit.unit)
    exact (congrArg (· ≫ F.map (𝟙 (X ⊗ Y))) h).trans
      (by rw [F.map_id, Category.comp_id]; exact (Category.id_comp _).symm)

end

variable [BraidedCategory C] [BraidedCategory D]

instance [F.Braided] : (map F).Braided where
  braided X Y := by
    change (mapTensorIso F X Y).hom ≫ (map F).map (β_ X Y).hom =
      (β_ _ _).hom ≫ (mapTensorIso F Y X).hom
    simp only [mapTensorIso_hom, braiding_matrix, map_reindex, reindexMap_comp]
    refine reindexMap_congr (fun _ => rfl) (fun i => ?_)
    rw [eqToHom_refl, Category.comp_id]
    exact Functor.LaxBraided.braided (F := F) (X.X i.1) (Y.X i.2)

section SameUniverse

variable {A B : Type*} [Category.{v} A] [Category.{v} B] [Preadditive A] [Preadditive B]
    (J : A ⥤ B) [J.Additive]

theorem map_eq_mapMat : map J = J.mapMat_ := rfl

instance : J.mapMat_.Additive := inferInstanceAs (map J).Additive
instance (k : Type*) [Semiring k] [Linear k A] [Linear k B] [J.Linear k] :
    J.mapMat_.Linear k := inferInstanceAs ((map J).Linear k)
instance [J.Full] : J.mapMat_.Full := inferInstanceAs (map J).Full
instance [J.Faithful] : J.mapMat_.Faithful := inferInstanceAs (map J).Faithful
instance [J.EssSurj] : J.mapMat_.EssSurj := inferInstanceAs (map J).EssSurj
instance [J.IsEquivalence] : J.mapMat_.IsEquivalence :=
  inferInstanceAs (map J).IsEquivalence

variable [MonoidalCategory A] [MonoidalCategory B] [MonoidalPreadditive A]
    [MonoidalPreadditive B]
instance [J.Monoidal] : J.mapMat_.Monoidal := inferInstanceAs (map J).Monoidal
instance [BraidedCategory A] [BraidedCategory B] [J.Braided] :
    J.mapMat_.Braided := inferInstanceAs (map J).Braided

end SameUniverse

end CatLib.AdditiveEnvelope
