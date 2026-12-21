/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 00:29:36 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.HopfAlgebra.ModuleFiberExact

/-! # Graded spaces as modules over the functions on a finite set -/
@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open MonoidalCategory
universe u v

open scoped ModuleCat
variable (k I : Type u) [Field k] [Fintype I]


abbrev sections (X : GradedVec k I) := ∀ i : I, X.obj.obj ⟨i⟩

instance sectionsTower (X : GradedVec k I) : IsScalarTower k (I → k) (sections k I X) where
  smul_assoc a r x := funext fun i => mul_smul a (r i) (x i)

instance sectionsFinite (X : GradedVec k I) : Module.Finite (I → k) (sections k I X) :=
  Module.Finite.of_restrictScalars_finite k (I → k) _

def bundle : GradedVec k I ⥤ FGModuleCat.{u} (I → k) where
  obj X := FGModuleCat.of (I → k) (sections k I X)
  map {X Y} f := FGModuleCat.ofHom {
    toFun x i := (f.hom.app ⟨i⟩).hom (x i)
    map_add' x y := funext fun i => map_add (f.hom.app ⟨i⟩).hom (x i) (y i)
    map_smul' r x := funext fun i => map_smul (f.hom.app ⟨i⟩).hom (r i) (x i) }

instance bundle_linear : (bundle k I).Linear k where
  map_smul _ _ := rfl

variable {k I} [DecidableEq I] {X Y : GradedVec k I}

def delta (k : Type u) [Field k] (i : I) : I → k := Pi.single i 1

omit [Fintype I] in
theorem diagonal (f : sections k I X →ₗ[I → k] sections k I Y) (x : sections k I X) (i : I) :
    f (Pi.single i (x i)) i = f x i := by
  have h : Pi.single i (x i) = delta k i • x := by
    funext j
    by_cases e : j = i
    · subst j; simp [delta]
    · simp [delta,Pi.single_eq_of_ne e]
  rw [h,map_smul]
  simp [delta]

def component (f : sections k I X →ₗ[I → k] sections k I Y) (i : I) :
    X.obj.obj ⟨i⟩ →ₗ[k] Y.obj.obj ⟨i⟩ where
  toFun x := f (Pi.single i x) i
  map_add' x y := by rw [Pi.single_add,map_add]; rfl
  map_smul' r x := by
    have e : (Pi.single i (r • x) : sections k I X) = (fun _ : I => r) • (Pi.single i x : sections k I X) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne h]
    rw [e,map_smul]
    rfl

instance bundle_full : (bundle k I).Full where
  map_surjective {X Y} f := by
    let g : sections k I X →ₗ[I → k] sections k I Y := f.hom.hom
    refine ⟨ObjectProperty.homMk (Discrete.natTrans fun i => ModuleCat.ofHom (component g i.as)),?_⟩
    exact FGModuleCat.hom_ext (LinearMap.ext fun x => funext (diagonal g x))

instance bundle_faithful : (bundle k I).Faithful where
  map_injective {X Y} f g e := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext ⟨i⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have t := congrArg (fun q : (bundle k I).obj X ⟶ (bundle k I).obj Y =>
      (q.hom.hom (Pi.single i x) : sections k I Y) i) e
    change (f.hom.app ⟨i⟩).hom ((Pi.single i x : sections k I X) i) =
      (g.hom.app ⟨i⟩).hom ((Pi.single i x : sections k I X) i) at t
    simpa using t

end CatLib.GradedVec
