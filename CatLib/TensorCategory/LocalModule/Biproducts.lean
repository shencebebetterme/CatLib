/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.SplitMonadAlgebra
public import CatLib.TensorCategory.LocalModule.Action
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-!
# Finite direct sums and direct summands of local modules

Let `A` be an algebra of a braided monoidal category `C`.

* A family of local `A`-modules whose underlying objects have a biproduct has a biproduct,
  computed on the underlying objects: `A` acts on `⨁ M j` summand by summand
  (`CatLib.LocalModules.biproductMod`, `CatLib.LocalModules.biproductBicone`,
  `CatLib.LocalModules.hasFiniteBiproducts`).
* If the underlying morphism of an endomorphism `e` of a local module `M` splits in `C` through
  an object `Y`, then `Y` is a local module and the two halves of the splitting are module maps
  (`CatLib.LocalModules.ofSplit`); so idempotents of local modules split when those of `C` do
  (`CatLib.LocalModules.isIdempotentComplete`).
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace CatLib.LocalModules
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A]

section Biproduct

variable [Preadditive C] [MonoidalPreadditive C]
variable {J : Type w} (M : J → LocalModules A) [HasBiproduct fun j => (M j).obj.A]

/-- The biproduct of the underlying objects of a family of local modules, with the action
computed summand by summand: the component at `j` of the action is the projection to `M j`
followed by the action of `M j`. -/
noncomputable def biproductMod : LocalModules A :=
  ofAction (X := ⨁ fun j => (M j).obj.A) {
    act := biproduct.lift fun j => biproduct.π (fun j => (M j).obj.A) j ▷ A ≫ (M j).obj.a
    unit := by
      refine biproduct.hom_ext _ _ fun j => ?_
      rw [Category.assoc, biproduct.lift_π, whisker_exchange_assoc, (M j).act_one,
        rightUnitor_naturality]
    assoc := by
      refine biproduct.hom_ext _ _ fun j => ?_
      simp only [Category.assoc, biproduct.lift_π]
      rw [← comp_whiskerRight_assoc, biproduct.lift_π, comp_whiskerRight, Category.assoc,
        whisker_exchange_assoc, (M j).act_mul, associator_inv_naturality_left_assoc] } (by
    refine biproduct.hom_ext _ _ fun j => ?_
    simp only [Category.assoc, biproduct.lift_π]
    rw [← braiding_naturality_right_assoc, ← braiding_naturality_left_assoc, (M j).act_local])

/-- The projection of the biproduct of local modules to a summand is a module map. -/
noncomputable def biproductπ (j : J) : biproductMod M ⟶ M j :=
  homMk (biproduct.π (fun j => (M j).obj.A) j) (biproduct.lift_π _ _)

/-- The inclusion of a summand into the biproduct of local modules is a module map. -/
noncomputable def biproductι (j : J) : M j ⟶ biproductMod M :=
  homMk (biproduct.ι (fun j => (M j).obj.A) j) (by
    classical
    refine biproduct.hom_ext _ _ fun i => ?_
    change ((M j).obj.a ≫ biproduct.ι (fun j => (M j).obj.A) j) ≫ biproduct.π _ i =
      (biproduct.ι (fun j => (M j).obj.A) j ▷ A ≫
        biproduct.lift fun j => biproduct.π (fun j => (M j).obj.A) j ▷ A ≫ (M j).obj.a) ≫
          biproduct.π _ i
    rw [Category.assoc, Category.assoc, biproduct.lift_π, ← comp_whiskerRight_assoc,
      biproduct.ι_π]
    by_cases h : j = i
    · subst h
      simp
    · simp [h])

/-- The bicone of local modules on the biproduct of the underlying objects. -/
noncomputable def biproductBicone : Bicone M where
  pt := biproductMod M
  π := biproductπ M
  ι := biproductι M
  ι_π j j' := by
    classical
    apply hom_ext
    by_cases h : j = j'
    · subst h
      rw [dite_eq_left rfl]
      exact biproduct.ι_π_self (fun j => (M j).obj.A) j
    · rw [dite_eq_right h]
      exact biproduct.ι_π_ne (fun j => (M j).obj.A) h

end Biproduct

variable (A) in
/-- Local modules have finite biproducts, computed on the underlying objects. -/
theorem hasFiniteBiproducts [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] :
    HasFiniteBiproducts (LocalModules A) :=
  ⟨fun _ => ⟨fun M => hasBiproduct_of_total (biproductBicone M) <| hom_ext <| by
    have h := (forget A).map_sum
      (fun j => (biproductBicone M).π j ≫ (biproductBicone M).ι j) Finset.univ
    exact h.trans biproduct.total⟩⟩

section Split
open MonadAlgebras
variable {M : LocalModules A} (e : M ⟶ M) {Y : C} (i : Y ⟶ M.obj.A) (p : M.obj.A ⟶ Y)

/-- A splitting of a local endomorphism on its carrier lifts through the
right module monad. The inclusion detects locality. -/
def ofSplit (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom.f) : LocalModules A := by
  let r := splitRetract e.hom i p hip hpi
  letI : IsSplitMono r.i.f := ⟨⟨p, hip⟩⟩
  exact ⟨_, isLocalModule_of_mono r.i M.property⟩

def ofSplitι (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom.f) : ofSplit e i p hip hpi ⟶ M := ⟨(splitRetract e.hom i p hip hpi).i⟩

def ofSplitπ (hip : i ≫ p = 𝟙 Y) (hpi : p ≫ i = e.hom.f) : M ⟶ ofSplit e i p hip hpi := ⟨(splitRetract e.hom i p hip hpi).r⟩

end Split

variable (A) in
/-- Idempotents of local modules split when those of the ambient category do. -/
theorem isIdempotentComplete [IsIdempotentComplete C] : IsIdempotentComplete (LocalModules A) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split M.obj.A e.hom.f
    (congrArg (forget A).map he)
  exact ⟨ofSplit e i p hip hpi, ofSplitι e i p hip hpi, ofSplitπ e i p hip hpi,
    hom_ext hip, hom_ext hpi⟩

end CatLib.LocalModules
