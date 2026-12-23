/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:00:22 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FamilySummands
public import CatLib.FusionCategory.FiniteDepth.Stabilization
public import CatLib.FusionCategory.FiniteDepth.AlgebraGraph
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Simple modules as Schur summands of free modules on a generating family -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteDepth
open CategoryTheory Category Limits MonoidalCategory LinearFamilyEquiv
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {H : Type*} [Category.{0} H] [Preadditive H]

theorem resolves_embedding (U : Mat_ H) : Resolves (Mat_.embedding H).obj U := by
  let e := Mat_.isoBiproductEmbedding U
  let Z := fun i => (Mat_.embedding H).obj (U.X i)
  exact ⟨_,inferInstance,U.X,fun i => e.hom ≫ biproduct.π Z i,
    fun i => biproduct.ι Z i ≫ e.inv,by
      simp only [assoc,← Preadditive.comp_sum]
      simp_rw [← assoc (biproduct.π _ _) (biproduct.ι _ _),← Preadditive.sum_comp,
        biproduct.total,id_comp,e.hom_inv_id]⟩

section
variable {C D : Type*} [Category.{0} C] [Abelian C] [Category.{0} D] [Abelian D]
    {I : Type*} (X : I → C) (gen : ∀ U, Resolves X U) (F : C ⥤ D) [F.Additive]

include gen in
theorem retract_generator (ss : ∀ V : D, IsFiniteSemisimple V)
    {U : C} {V : D} [Simple V] (r : Retract V (F.obj U)) :
    ∃ i, Nonempty (Retract V (F.obj (X i))) := by
  obtain ⟨J,_,a,p,q,t⟩ := gen U
  obtain ⟨j,h⟩ : ∃ j, r.i ≫ F.map (p j) ≠ 0 := by
    by_contra! h
    have w : r.i ≫ F.map (∑ j, p j ≫ q j) = 0 := by
      rw [F.map_sum,Preadditive.comp_sum]
      simp only [F.map_comp,← assoc,h,zero_comp,Finset.sum_const_zero]
    rw [t,F.map_id,comp_id] at w
    exact id_nonzero V (by rw [← r.retract,w,zero_comp])
  obtain ⟨b,e⟩ := (ss _).simple_map_retract h
  exact ⟨a j,⟨⟨_,b,e⟩⟩⟩

end

variable (k : Type) [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A)
    {I : Type*} (X : I → C) (gen : ∀ U, Resolves X U)

/-- All simple internal modules occur as summands of the free modules on X. -/
def freeClasses : SimpleClass (RightModules A) ≃
    Classes k (fun i => (rightModuleMonad A).free.obj (X i)) := by
  have := RightModules.finiteAbelian_of_separable k A sep
  have ss := RightModules.semisimple_of_fusion k sep
  have key (j : SimpleClass (RightModules A)) : toSkeleton j.rep ∈
      Classes k (fun i => (rightModuleMonad A).free.obj (X i)) := by
    obtain ⟨i,r⟩ := retract_generator X gen _ ss
      (RightModules.nonempty_freeRetract sep j.rep).some
    exact ⟨i,j.rep,r,split_of_isAlgClosed _ k _,rfl⟩
  refine Equiv.ofBijective (fun j => ⟨_,key j⟩) ⟨?_,?_⟩
  · intro i j h
    exact i.of_rep.symm.trans ((SimpleClass.of_eq_iff.mpr
      (toSkeleton_eq_toSkeleton_iff.mp (congrArg Subtype.val h))).trans j.of_rep)
  · rintro ⟨v,i,U,_,s,rfl⟩
    have := (ss U).simple_of_scalar_end k s
    exact ⟨SimpleClass.of U,Subtype.ext (toSkeleton_eq_toSkeleton_iff.mpr
      (SimpleClass.of_eq_iff.mp (SimpleClass.of U).of_rep))⟩

theorem freeClasses_val (j : SimpleClass (RightModules A)) :
    (freeClasses k A sep X gen j).val = toSkeleton j.rep := rfl

end CatLib.FiniteDepth
