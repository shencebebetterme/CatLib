/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Grothendieck.BasedRing.
-/
module
/-
The Grothendieck ring of a semisimple multitensor category is a based ring.
-/
public import CatLib.TensorCategory.Grothendieck.BasedRing
public import CatLib.TensorCategory.Grothendieck.SimpleClasses
public import CatLib.FusionRing.Positive.Basic

@[expose] public section
open CatLib
/-! # The Grothendieck ring of a multifusion category is a based ring -/

namespace CatLib
open TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section UnitHom

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]

end UnitHom

namespace GrothendieckRing

open ZPlusRingB

section BasedRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C] {ι : Type*}
  (b : Basis ι ℤ (GrothendieckRing C)) {X : ι → C} (hX : ∀ i, Simple (X i))
  (hbX : ∀ i, b i = of (X i))

include k hX hbX

/-- In a basis of the Grothendieck ring formed by the classes of simple objects `X i`, the
coordinate of the class of `Y` at `i` is the dimension of the space of morphisms from `X i`
to `Y`. -/
theorem repr_mk_eq_finrank_hom (Y : C) (i : ι) :
    b.repr (of Y) i = (finrank k (X i ⟶ Y) : ℤ) := by
  classical
  let := AdmitsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := AdmitsLocallyFinite.finite_hom
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X i)
  rw [← hm]
  refine addMonoidHom_ext_int b (f := ((Finsupp.applyAddHom i).comp
    b.repr.toLinearMap.toAddMonoidHom)) (g := m) (fun j => ?_) (of Y)
  change b.repr (b j) i = m (b j)
  rw [hbX j, hm, ← hbX j, Basis.repr_self, Finsupp.single_apply]
  have := hX i
  have := hX j
  split_ifs with hji
  · subst hji
    rw [finrank_endomorphism_simple_eq_one k (X j), Nat.cast_one]
  · rw [finrank_hom_simple_simple_eq_zero_of_not_iso k, Nat.cast_zero]
    exact fun e => hji (b.injective (by rw [hbX, hbX, of_iso e.symm]))

end BasedRing

section Main

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
  (hb : Set.range b = simpleClasses C)

include k hb

end Main

end GrothendieckRing

end CatLib
