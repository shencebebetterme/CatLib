/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:17:26 +08:00
-/
module

public import CatLib.FusionCategory.MugerModular

/-! # Prime decomposition of modular categories

Müger, *On the structure of modular categories*, Definition 4.4 and
Theorem 4.5. The product is parenthesized. Each internal node records
a ribbon equivalence with the componentwise Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory Limits MonoidalCategory DeligneTensorProduct
open scoped CategoryTheory.Prod
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- A modular category is prime if the only full replete modular
subcategories are the sums of units and the entire category. -/
def IsPrimeModular {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (r : RibbonStructure C) : Prop :=
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  letI := Fintype.ofFinite (SimpleClass C)
  r.IsModular k ∧ ∀ S : ClosedSimpleClasses k C, (r.pullback S.property.ι).IsModular k →
    S = ClosedSimpleClasses.trivial k ∨ S = ⊤

/-- Finite products up to linear ribbon equivalence. The twist identity
at each node specifies the product twist uniquely. -/
inductive PrimeProduct : ∀ {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C],
    RibbonStructure C → Prop where
  | prime {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
      {r : RibbonStructure C} (h : r.IsPrimeModular k) : PrimeProduct r
  | product {C A B : Type (u+1)} [Category.{u} C] [Category.{u} A] [Category.{u} B]
      [BraidedFusionCategory k C] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
      {r : RibbonStructure C} {a : RibbonStructure A} {b : RibbonStructure B}
      (t : RibbonStructure (FusionProduct k A B))
      (twist : t.θ.hom = (ofFusion k A B).productEnd a.θ.hom b.θ.hom)
      (equiv : EquivalentOver k r t)
      (left : PrimeProduct a) (right : PrimeProduct b) : PrimeProduct r

/-- Every modular category is ribbon equivalent to a finite product of
prime modular categories. No uniqueness is asserted. -/
theorem prime_decomposition {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (r : RibbonStructure C) (hm : r.IsModular k) : r.PrimeProduct k := by
  classical
  suffices ∀ n : ℕ, Nat.card (SimpleClass C) ≤ n → r.PrimeProduct k from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    intro hn
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := Fintype.ofFinite (SimpleClass C)
    by_cases prime : ∀ S : ClosedSimpleClasses k C, (r.pullback S.property.ι).IsModular k →
        S = ClosedSimpleClasses.trivial k ∨ S = ⊤
    · exact .prime ⟨hm,prime⟩
    push Not at prime
    obtain ⟨S,hs,nontriv,proper⟩ := prime
    let := BraidedFusionCategory.ofExisting k S.Category
    let := BraidedFusionCategory.ofExisting k S.centralizer.Category
    have nd := (r.pullback S.property.ι).isMugerNondegenerate_of_isModular k hs
    have proper' : S.centralizer ≠ ⊤ := by
      intro eq
      apply nontriv
      simpa only [eq, inf_top_eq] using S.nondegenerate_iff_inf_centralizer.mp nd
    obtain ⟨t,tw,eq⟩ := S.mugerRibbonSplitting nd r
    exact .product (a := r.pullback S.property.ι) (b := r.pullback S.centralizer.property.ι)
      t ((ofFusion k S.Category S.centralizer.Category).eq_productEnd_iff _ _ _ |>.mpr tw) eq
      (ih _ (lt_of_lt_of_le (S.rank_lt_of_ne_top proper) hn) _ hs le_rfl)
      (ih _ (lt_of_lt_of_le (S.centralizer.rank_lt_of_ne_top proper') hn) _
        (S.modular_centralizer r hm hs) le_rfl)

end CatLib.RibbonStructure
