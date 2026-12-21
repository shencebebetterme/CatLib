/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:54:29 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Simples

/-! # Dagger models for linear functors on semisimple C*-categories -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

open CatLib.Unitary

omit [Linear ℂ C] [CStarCategory C] in
theorem Resolution.test {ι : Type*} [Fintype ι] {S : ι → C} (R : Resolution S X)
    {f g : X ⟶ Y} (h : ∀ i, R.incl i ≫ f = R.incl i ≫ g) : f = g := by
  calc
    f = (∑ i, R.proj i ≫ R.incl i) ≫ f := by rw [R.total,id_comp]
    _ = (∑ i, R.proj i ≫ R.incl i) ≫ g := by simp only [Preadditive.sum_comp,Category.assoc,h]
    _ = g := by rw [R.total,id_comp]

theorem Resolution.test_right {ι : Type*} [Fintype ι] {S : ι → C} (R : Resolution S Y)
    {f g : X ⟶ Y} (h : ∀ i, f ≫ dagger (R.incl i) = g ≫ dagger (R.incl i)) : f = g := by
  have t : dagger f = dagger g := R.test (fun i => by simpa using congrArg dagger (h i))
  simpa using congrArg dagger t

variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [CStarCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]

theorem gram_map {m n : ℕ} {S : Fin m → Skeleton C} {T : Fin n → Skeleton C}
    (h : ∀ i, ScalarEnd ((fromSkeleton C).obj (S i)))
    (k : ∀ j, ScalarEnd ((fromSkeleton C).obj (T j)))
    (R : Resolution (fun i => (fromSkeleton C).obj (S i)) X)
    (L : Resolution (fun j => (fromSkeleton C).obj (T j)) Y)
    (f : X ⟶ Y) :
    F.map f ≫ (L.orthogonal.map F).gram =
      (R.orthogonal.map F).gram ≫ dagger (F.map (dagger f)) := by
  apply (R.orthogonal.map F).test
  intro i
  apply (L.orthogonal.map F).test_right
  intro j
  rw [← Category.assoc _ (R.orthogonal.map F).gram,Resolution.incl_gram,
    Category.assoc,Category.assoc,Resolution.gram_incl,Category.assoc,
    ← DaggerCategory.dagger_comp,← DaggerCategory.dagger_comp]
  dsimp only [Resolution.map]
  rw [← F.map_comp,← F.map_comp,← F.map_comp,← F.map_comp]
  have w := scalar_map F (k j) (h i) (L.orthogonal.incl j ≫ dagger f ≫ R.orthogonal.proj i)
  rw [Category.assoc,← w,DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,R.orthogonal_proj,
    DaggerCategory.dagger_dagger,← L.orthogonal_proj,DaggerCategory.dagger_dagger,Category.assoc]

/-- No finiteness assumption on the target, or on the set of source simple classes. -/
theorem SemisimpleDagger.model (h : SemisimpleDagger C) :
    ∃ (G : C ⥤ D) (_ : F ≅ G), PreservesDagger G := by
  choose n T s t using h.representatives
  let R (X : C) := (t X).some
  let e (X : C) := ((R X).orthogonal.map F).metric
  let G : C ⥤ D := {
    obj := F.obj
    map := fun {X Y} f => (e X).inv ≫ F.map f ≫ (e Y).hom
    map_id := by intro; simp
    map_comp := by intros; simp }
  refine ⟨G,NatIso.ofComponents e (fun f => by simp [G]),?_⟩
  intro X Y f
  have a : F.map (dagger f) ≫ (e X).hom ≫ (e X).hom =
      ((e Y).hom ≫ (e Y).hom) ≫ dagger (F.map f) := by
    have w := gram_map F (s Y) (s X) (R Y) (R X) (dagger f)
    rw [DaggerCategory.dagger_dagger] at w
    rw [Resolution.metric_sq,Resolution.metric_sq]
    exact w
  dsimp only [G]
  rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,
    self_adjoint_inv (show dagger (e X).hom = _ from Resolution.metric_adjoint _),
    show dagger (e Y).hom = _ from Resolution.metric_adjoint _]
  apply (cancel_epi (e Y).hom).mp
  apply (cancel_mono (e X).hom).mp
  simpa only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id,comp_id] using a

end CatLib.CStarCategory
