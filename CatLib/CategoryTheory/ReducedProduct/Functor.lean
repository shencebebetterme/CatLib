/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:42:19 +08:00
-/
module

public import CatLib.CategoryTheory.ReducedProduct.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-! # Functors into reduced products

If a family of additive functors eventually splits a given short
complex, the induced functor into the reduced product splits it.
There is no compatibility condition on the different splittings.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace ReducedProduct
open Filter Functor.Monoidal Functor.LaxMonoidal

variable {ι : Type w} (U : Filter ι) {C : ι → Type u} [∀ i, Category.{v} (C i)]
    {A : Type*} [Category* A] (F : ∀ i, A ⥤ C i)

/-- Simultaneously apply all the functors, and take germs on morphisms. -/
def functor : A ⥤ ReducedProduct U C where
  obj X := ⟨fun i => (F i).obj X⟩
  map f := hom fun i => (F i).map f
  map_id _ := DepGerm.congr fun i => (F i).map_id _
  map_comp _ _ := DepGerm.congr fun i => (F i).map_comp _ _

section
variable [MonoidalCategory A] [∀ i, MonoidalCategory (C i)]

instance monoidalFunctor [∀ i, (F i).Monoidal] : (functor U F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := iso fun i => εIso (F i)
    μIso := fun X Y => iso fun i => μIso (F i) X Y
    μIso_hom_natural_left := fun f X => DepGerm.congr fun i => μ_natural_left (F i) f X
    μIso_hom_natural_right := fun X f => DepGerm.congr fun i => μ_natural_right (F i) X f
    associativity := fun X Y Z => DepGerm.congr fun i => associativity (F i) X Y Z
    left_unitality := fun X => DepGerm.congr fun i => left_unitality (F i) X
    right_unitality := fun X => DepGerm.congr fun i => right_unitality (F i) X }

instance braidedFunctor [BraidedCategory A] [∀ i, BraidedCategory (C i)]
    [∀ i, (F i).Braided] : (functor U F).Braided where
  braided X Y := DepGerm.congr fun i => Functor.LaxBraided.braided (F := F i) X Y

end

variable [Preadditive A] [∀ i, Preadditive (C i)] [∀ i, (F i).Additive]

instance additiveFunctor : (functor U F).Additive where
  map_add := DepGerm.congr fun i => (F i).map_add

instance linearFunctor (k : Type*) [Semiring k] [Linear k A] [∀ i, Linear k (C i)]
    [∀ i, (F i).Linear k] : (functor U F).Linear k where
  map_smul f r := DepGerm.congr fun i => (F i).map_smul r f

/-- The splitting equation only needs to hold eventually. -/
theorem splitting (S : ShortComplex A) (h : ∀ᶠ i in U, Nonempty (S.map (F i)).Splitting) :
    Nonempty (S.map (functor U F)).Splitting := by
  classical
  let good (i : ι) := Nonempty (S.map (F i)).Splitting
  let r (i : ι) : (F i).obj S.X₂ ⟶ (F i).obj S.X₁ := if e : good i then e.some.r else 0
  let s (i : ι) : (F i).obj S.X₃ ⟶ (F i).obj S.X₂ := if e : good i then e.some.s else 0
  refine ⟨⟨hom r, hom s, ?_, ?_, ?_⟩⟩
  · apply DepGerm.mk_eq.mpr
    exact h.mono fun i e => show (F i).map S.f ≫ r i = 𝟙 _ from by
      simp only [r,show good i from e,dite_true]
      exact e.some.f_r
  · apply DepGerm.mk_eq.mpr
    exact h.mono fun i e => show s i ≫ (F i).map S.g = 𝟙 _ from by
      simp only [s,show good i from e,dite_true]
      exact e.some.s_g
  · apply DepGerm.mk_eq.mpr
    exact h.mono fun i e => show r i ≫ (F i).map S.f + (F i).map S.g ≫ s i = 𝟙 _ from by
      simp only [r,s,show good i from e,dite_true]
      exact e.some.id

end ReducedProduct
end CatLib
