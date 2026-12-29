/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:04:16 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Braided

/-! # Extending identities of crossings from a generating realization

For a fixed trivalent basis, equality of R-symbols implies equality of
the braiding structures. In particular the comparison does not require
quotienting by automorphisms of the underlying tensor category.
-/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {k S : Type*} [CommRing k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {P : Realization k C N}

/-- Test a morphism out of an additive functor on the generating objects. -/
theorem Generates.map_ext (p : P.Generates) {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (h : ∀ s (i : P.X s ⟶ X), F.map i ≫ f = F.map i ≫ g) : f = g := by
  obtain ⟨n,l,i,r,_,_,e⟩ := p X
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← e,
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, h]

variable (P)

/-- Regard the R-symbols as a function of the braiding on a fixed category. -/
def crossings (b : BraidedCategory C) : S → S → S → k := P.rSymbol

theorem crossings_injective [MonoidalPreadditive C] (p : P.Generates) :
    Function.Injective P.crossings := by
  intro b c h
  have form (d : BraidedCategory C) (s t : S) :
      (@BraidedCategory.braiding C _ _ d (P.X s) (P.X t)).hom =
        ∑ a, P.crossings d s t a • (P.w s t a ≫ P.v t s a) := P.braiding_eq_sum s t
  have eq : @BraidedCategory.braiding C _ _ b = @BraidedCategory.braiding C _ _ c := by
    funext X Y
    apply Iso.ext
    apply p.map_ext (tensorRight Y)
    intro s i
    rw [(show (tensorRight Y).map i = i ▷ Y from rfl),
      @BraidedCategory.braiding_naturality_left C _ _ b _ _ i Y,
      @BraidedCategory.braiding_naturality_left C _ _ c _ _ i Y]
    congr 1
    apply p.map_ext (tensorLeft (P.X s))
    intro t j
    rw [(show (tensorLeft (P.X s)).map j = P.X s ◁ j from rfl),
      @BraidedCategory.braiding_naturality_right C _ _ b (P.X s) _ _ j,
      @BraidedCategory.braiding_naturality_right C _ _ c (P.X s) _ _ j, form, form c, h]
  cases b
  cases c
  congr

end FSymbol.Realization
