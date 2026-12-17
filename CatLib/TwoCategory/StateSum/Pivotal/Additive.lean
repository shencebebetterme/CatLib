/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:09:27 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Horizontal
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # Dimensions and simple multiplicities

Douglas–Reutter, Appendix B, Proposition B.1 and Lemma B.2.
We work with an arbitrary scalar cyclic trace for additivity, then
combine it with the cut through a simple object to give a dimension
identity for the coefficients of horizontal composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Limits Bicategory Gray
open scoped Classical

section Cyclic
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  (t : CyclicTrace k C k)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The trace of an identity adds over the summands in any finite
biproduct presentation `e : X ≅ ⨁ s`. -/
theorem trace_id_sum {J : Type*} [Fintype J] {s : J → C} {X : C} (e : X ≅ ⨁ s) :
    t.tr X (𝟙 X) = ∑ j, t.tr (s j) (𝟙 (s j)) := by
  let p j := e.hom ≫ biproduct.π s j
  let i j := biproduct.ι s j ≫ e.inv
  have h : ∑ j, p j ≫ i j = 𝟙 X := by
    simp only [p,i,Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π s _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  rw [trace_resolution t p i h]
  simp [p,i]

/-- Count the summands by their Hom dimensions. The trace may be degenerate. -/
theorem trace_id_simples [IsAlgClosed k] [LocallyFinite k C] [Fintype (SimpleClass C)]
    {X : C} (h : IsFiniteSemisimple X) :
    ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : k) * t.tr i.rep (𝟙 i.rep) =
      t.tr X (𝟙 X) := by
  obtain ⟨n,v,⟨e⟩⟩ := h.exists_rep_decomposition
  have counts (i : SimpleClass C) : Module.finrank k (i.rep ⟶ X) =
      ∑ j, if v j = i then 1 else 0 := by
    rw [SimpleClass.finrank_hom_of_decomposition k v e, finrank_endomorphism_simple_eq_one k,
      mul_one, Fintype.card_subtype, Finset.card_filter]
  rw [trace_id_sum t e]
  simp_rw [counts, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

end Cyclic

variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y Z : B}
  (S : Surface G) (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

/-- Additivity of 1-morphism dimension with the actual simple multiplicities. -/
theorem Surface.dim_additive [Fintype (SimpleClass (X ⟶ Y))] (f : X ⟶ Y) :
    ∑ i : SimpleClass (X ⟶ Y), (Module.finrank k (i.rep ⟶ f) : k) * S.dim k lin i.rep =
      S.dim k lin f := by
  let := LocallyFiniteSemisimple.finite (k := k) X Y
  exact trace_id_simples (S.trace k lin X Y) (LocallyFiniteSemisimple.semisimple (k := k) f)

/-- Horizontal multiplicities weighted by dimension give the relative product. -/
theorem Surface.dim_fusion [SimpleObject Y] [Fintype (SimpleClass (X ⟶ Z))]
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∑ i : SimpleClass (X ⟶ Z), (Module.finrank k (i.rep ⟶ (f ≫ g)) : k) * S.dim k lin i.rep =
      S.dim k lin f * S.dim k lin g / S.dim k lin (𝟙 Y) :=
  (S.dim_additive k lin (f ≫ g)).trans (S.dim_comp k lin f g)

end CatLib.TwoCategory.StateSum
