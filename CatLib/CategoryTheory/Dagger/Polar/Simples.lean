/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:53:33 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum

/-! # Semisimple C*-categories with arbitrarily many simple classes -/
@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X Y Z W : C}

open Limits
def ScalarEnd (X : C) := ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 _

/-- Every object is a finite direct sum of objects with scalar endomorphisms.
Allowing the zero object as a summand does not affect this condition. -/
def SemisimpleDagger (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] :=
  ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, ScalarEnd (S i)) ∧ Nonempty (Resolution S X)

omit [CStarCategory C] in
theorem ScalarEnd.iso (h : ScalarEnd X) (e : Y ≅ X) : ScalarEnd Y := by
  intro f
  obtain ⟨z,hz⟩ := h (e.inv ≫ f ≫ e.hom)
  exact ⟨z,by simpa using congrArg (fun k => e.hom ≫ k ≫ e.inv) hz⟩

theorem ScalarEnd.hasIso (h : ScalarEnd X) (k : ScalarEnd Y) {f : X ⟶ Y} (p : f ≠ 0) :
    Nonempty (X ≅ Y) := by
  obtain ⟨c,e⟩ := h (f ≫ dagger f)
  obtain ⟨d,r⟩ := k (dagger f ≫ f)
  have a : c ≠ 0 := by
    intro w
    exact p ((comp_dagger_eq_zero_iff _).mp (by rw [e,w,zero_smul]))
  have b : d ≠ 0 := by
    intro w
    exact p ((dagger_comp_eq_zero_iff _).mp (by rw [r,w,zero_smul]))
  have u : f ≫ (c⁻¹ • dagger f) = 𝟙 _ := by rw [Linear.comp_smul,e,inv_smul_smul₀ a]
  have v : (d⁻¹ • dagger f) ≫ f = 𝟙 _ := by rw [Linear.smul_comp,r,inv_smul_smul₀ b]
  have t : d⁻¹ • dagger f = c⁻¹ • dagger f := by
    simpa only [u,v,comp_id,id_comp] using (Category.assoc (d⁻¹ • dagger f) f (c⁻¹ • dagger f)).symm
  exact ⟨⟨f,c⁻¹ • dagger f,u,t ▸ v⟩⟩

def Resolution.replace {n : ℕ} {S T : Fin n → C} (R : Resolution S X) (e : ∀ i, T i ≅ S i) :
    Resolution T X where
  proj i := R.proj i ≫ (e i).inv
  incl i := (e i).hom ≫ R.incl i
  self i := by simp [reassoc_of% (R.self i)]
  other h := by simp [reassoc_of% (R.other h)]
  total := by simp [R.total]

omit [CStarCategory C] in
theorem SemisimpleDagger.representatives (h : SemisimpleDagger C) (X : C) :
    ∃ (n : ℕ) (T : Fin n → Skeleton C),
      (∀ i, ScalarEnd ((fromSkeleton C).obj (T i))) ∧
      Nonempty (Resolution (fun i => (fromSkeleton C).obj (T i)) X) := by
  obtain ⟨n,S,k,⟨R⟩⟩ := h X
  let e (i : Fin n) := fromSkeletonToSkeletonIso (S i)
  exact ⟨n,fun i => toSkeleton (S i),fun i => (k i).iso (e i),⟨R.replace e⟩⟩

variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [CStarCategory D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]

theorem scalar_map {i j : Skeleton C} (h : ScalarEnd ((fromSkeleton C).obj i))
    (k : ScalarEnd ((fromSkeleton C).obj j))
    (f : (fromSkeleton C).obj i ⟶ (fromSkeleton C).obj j) :
    F.map (dagger f) = dagger (F.map f) := by
  by_cases p : f = 0
  · simp [p]
  have t : i = j := by
    simpa using toSkeleton_eq_toSkeleton_iff.mpr (h.hasIso k p)
  subst j
  obtain ⟨c,rfl⟩ := h f
  simp

def Resolution.map {n : ℕ} {S : Fin n → C} (R : Resolution S X) :
    Resolution (fun i => F.obj (S i)) (F.obj X) where
  proj i := F.map (R.proj i)
  incl i := F.map (R.incl i)
  self i := by rw [← F.map_comp,R.self,F.map_id]
  other h := by rw [← F.map_comp,R.other h,F.map_zero]
  total := by simp only [← F.map_comp,← F.map_sum,R.total,F.map_id]

end CatLib.CStarCategory
