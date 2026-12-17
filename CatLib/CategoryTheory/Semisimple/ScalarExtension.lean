/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:20:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalScalarExtension
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Split semisimplicity after extension of scalars

Schur generators remain Schur generators. In particular an idempotent
completion is unnecessary when the category is split semisimple.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] linear

variable {K L C I : Type*} [Field K] [Field L] [Algebra K L]
    [Category* C] [Preadditive C] [Linear K C]
local notation "D" => ScalarExtension K L C
local notation "F" => of K L C

instance [HasFiniteBiproducts C] : HasFiniteBiproducts D where
  out n := ⟨fun A => by
    let B := fun i => (A i).right
    let b : Bicone A := (F).mapBicone (biproduct.bicone B)
    apply hasBiproduct_of_total b
    dsimp only [b]
    simp_rw [Functor.mapBicone_π,Functor.mapBicone_ι,← Functor.map_comp]
    erw [← Functor.map_sum,IsBilimit.total (biproduct.isBilimit B)]
    exact (F).map_id _⟩

variable (L)

/-- The canonical map on scalar endomorphisms remains bijective on
an absolutely simple object. -/
theorem scalars {X : C} (s : Function.Bijective (algebraMap K (End X))) :
    Function.Bijective (algebraMap L (End ((F).obj X))) := by
  have ne : 𝟙 X ≠ 0 := by
    intro h
    apply one_ne_zero (α := K)
    apply s.1
    rw [map_one,map_zero]
    exact End.ext h
  have nz : 𝟙 ((F).obj X) ≠ 0 := by
    intro e
    apply ne
    apply (F).map_injective
    exact ((F).map_id X).trans (e.trans ((F).map_zero _ _).symm)
  constructor
  · intro a b h
    exact smul_left_injective L nz (congrArg End.asHom h)
  · intro f
    suffices ∃ a : L, a • 𝟙 ((F).obj X) = f.asHom by
      exact ⟨this.choose,End.ext this.choose_spec⟩
    generalize f.asHom = g
    induction g using map_induction with
    | map g =>
      obtain ⟨a,h⟩ := s.2 (End.of g)
      have eq : a • 𝟙 X = g := congrArg End.asHom h
      exact ⟨algebraMap K L a,by rw [← eq,of_smul]; rfl⟩
    | smul a _ h =>
      obtain ⟨b,rfl⟩ := h
      exact ⟨a*b,mul_smul ..⟩
    | add _ _ h i =>
      obtain ⟨a,rfl⟩ := h
      obtain ⟨b,rfl⟩ := i
      exact ⟨a+b,add_smul ..⟩

/-- Extend a given set of Schur generators, preserving its labels. -/
def generators (d : SchurGenerators K I C) : SchurGenerators L I D where
  obj i := (F).obj (d.obj i)
  scalars i := scalars L (d.scalars i)
  orthogonal {i j} ne f := by
    induction f using map_induction with
    | map g => rw [d.orthogonal ne g,Functor.map_zero]
    | add _ _ h i => rw [h,i,zero_add]
    | smul _ _ h => rw [h,smul_zero]
  generate X := by
    obtain ⟨n,a,p,q,total⟩ := d.generate X.right
    refine ⟨n,a,fun i => (F).map (p i),fun i => (F).map (q i),?_⟩
    simp_rw [← Functor.map_comp]
    erw [← Functor.map_sum,total]
    exact (F).map_id _

end CatLib.ScalarExtension
