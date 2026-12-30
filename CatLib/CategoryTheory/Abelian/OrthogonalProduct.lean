/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:42:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SerreSubcategory
public import CatLib.CategoryTheory.Biproducts.Tuple

/-! # Products from finite orthogonal decompositions

The sum functor out of a family of full subcategories is fully faithful
if there are no arrows between different blocks except zero. For a
finite family of Serre subcategories, a decomposition using arbitrary
repetitions and omissions already suffices for essential surjectivity.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleDirectSum
open CategoryTheory Limits
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {I M : Type*} [Finite I] [Category* M] [Abelian M] (S : I → ObjectProperty M)

/-- Form the direct sum of a tuple of objects in full subcategories. -/
def assemble : (∀ i, (S i).FullSubcategory) ⥤ M :=
  (Functor.pi fun i => (S i).ι) ⋙ Pi.biproductFunctor I M

instance : (assemble S).Faithful where
  map_injective {X Y} f g h := by
    change biproduct.map (fun i => (f i).hom) = biproduct.map (fun i => (g i).hom) at h
    funext i
    apply (S i).hom_ext
    simpa using congrArg (fun u => biproduct.ι _ i ≫ u ≫ biproduct.π _ i) h

/-- Orthogonality eliminates all off-diagonal entries. -/
theorem assemble_full
    (orth : ∀ {i j}, i ≠ j → ∀ {X Y}, S i X → S j Y → ∀ f : X ⟶ Y, f = 0) :
    (assemble S).Full where
  map_surjective {X Y} f := by
    let A := fun i => (X i).obj
    let B := fun i => (Y i).obj
    change ⨁ A ⟶ ⨁ B at f
    let g := fun i => biproduct.ι A i ≫ f ≫ biproduct.π B i
    refine ⟨fun i => (S i).homMk (g i), ?_⟩
    change biproduct.map g = f
    apply biproduct.hom_ext'
    intro i
    apply biproduct.hom_ext
    intro j
    by_cases hij : i = j
    · subst j
      simp [g]
    · exact (orth hij (X i).property (Y j).property _).trans
        (orth hij (X i).property (Y j).property _).symm

/-- Sum the terms with a fixed component label. Empty fibers give zero. -/
theorem assemble_essSurj
    (serre : ∀ i, (S i).IsSerreClass)
    (split : ∀ X, ∃ (n : ℕ) (V : Fin n → M), (∀ a, ∃ i, S i (V a)) ∧ Nonempty (X ≅ ⨁ V)) :
    (assemble S).EssSurj where
  mem_essImage X := by
    obtain ⟨n, V, hV, ⟨e⟩⟩ := split X
    choose a ha using hV
    let B i := {j // a j = i}
    let W (i : I) (j : B i) := V j.val
    have h (i : I) : S i (⨁ W i) := by
      let := serre i
      apply (S i).prop_of_mono (biproduct.isoProduct (W i)).hom
      apply (S i).prop_product
      rintro ⟨j, rfl⟩
      exact ha j
    refine ⟨fun i => ⟨⨁ W i, h i⟩, ⟨?_⟩⟩
    exact biproductBiproductIso B W ≪≫
      biproduct.whiskerEquiv (g := V) (Equiv.sigmaFiberEquiv a) (fun _ => Iso.refl _) ≪≫ e.symm

end CatLib.ModuleDirectSum
