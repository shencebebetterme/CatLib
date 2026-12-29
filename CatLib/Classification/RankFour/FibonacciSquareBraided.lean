/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:40:07 +08:00
-/
module

public import CatLib.Classification.RankFour.FibonacciSquareTensor
public import CatLib.Modular.TwistTransport

/-! # Braided equivalences of squares of the Fibonacci rule

The two generators are the nonunit simples whose squares are supported
on the unit and themselves. Their unordered pair is therefore intrinsic.
Twists on them detect a braided equivalence of the factors, and either
matching gives an equivalence of the two products.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open CategoryTheory MonoidalCategory ClosedSimpleClasses DeligneTensorProduct
open RankFour FusionCenter TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

abbrev Square.Twist := {t : ℂ // IsPrimitiveRoot t 5}

namespace SquareFactors
variable {C D : Type*} [CategoryTheory.Category.{_} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [CategoryTheory.Category.{_} D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (P : SquareFactors C) (Q : SquareFactors D)

theorem match_generator (V : SquareFactors C) (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    P.index a = V.index 1 ∨ P.index a = V.index 2 := by
  obtain ⟨b,e⟩ := V.index.surjective (P.index a)
  have hb : b ≠ 0 := by
    intro h
    rw [h,V.unit,← P.unit] at e
    exact ne_zero a ha (P.index.injective e.symm)
  have hc : ∀ i, Model.fibonacciSquared.table b b i ≠ 0 → i = 0 ∨ i = b := by
    intro i
    rw [← V.table]
    obtain ⟨j,p⟩ := P.index.surjective (V.index i)
    change fusionMultiplicity ℂ (V.index b).rep (V.index b).rep (V.index i).rep ≠ 0 → _
    rw [e,← p]
    intro h
    rcases P.closed a ha j h with rfl|rfl
    · exact .inl (V.index.injective (p.symm.trans (P.unit.trans V.unit.symm)))
    · exact .inr (V.index.injective (p.symm.trans e.symm))
  have h := (by decide : ∀ b : Fin 4, b ≠ 0 →
    (∀ i, Model.fibonacciSquared.table b b i ≠ 0 → i = 0 ∨ i = b) → b = 1 ∨ b = 2) b hb hc
  rw [← e]
  exact h.imp (congrArg V.index) (congrArg V.index)

/-- The unordered generator pair is independent of all labeling choices. -/
theorem generators_eq (V : SquareFactors C) :
    s(P.index 1,P.index 2) = s(V.index 1,V.index 2) := by
  have ne := P.index.injective.ne (by decide : (1 : Fin 4) ≠ 2)
  rw [Sym2.eq_iff]
  rcases P.match_generator V 1 (.inl rfl) with h|h <;>
    rcases P.match_generator V 2 (.inr rfl) with p|p
  · exact (ne (h.trans p.symm)).elim
  · exact .inl ⟨h,p⟩
  · exact .inr ⟨h,p⟩
  · exact (ne (h.trans p.symm)).elim

variable [BraidedCategory C] [BraidedCategory D] (r : RibbonStructure C) (s : RibbonStructure D)

theorem primitive (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    IsPrimitiveRoot (twistScalar ℂ r (P.index a)) 5 := by
  rw [← P.factor_twist r a ha]
  exact (P.fibonacci a ha).primitive _

def twists : Sym2 Square.Twist :=
  s(⟨twistScalar ℂ r (P.index 1),P.primitive r 1 (.inl rfl)⟩,
    ⟨twistScalar ℂ r (P.index 2),P.primitive r 2 (.inr rfl)⟩)

theorem twists_eq (h : IsBraidedEquivalent ℂ C D) : P.twists r = Q.twists s := by
  obtain ⟨E,b,a,l⟩ := (isBraidedEquivalent_iff ℂ C D).mp h
  let := P.uniquePivot
  have t (i) := twistScalar_map_equivalence (k := ℂ) r s E (r.map_of_unique_pivot s E.functor) i
  apply Sym2.map.injective Subtype.val_injective
  simp only [twists,Sym2.map_mk]
  rw [← t, ← t]
  exact congrArg (Sym2.map (twistScalar ℂ s)) ((P.map E).generators_eq Q)

section Standard
variable {A B : Type 1} [CategoryTheory.Category.{0} A] [FusionCategory ℂ A]
    [Fintype (SimpleClass A)] [CategoryTheory.Category.{0} B] [FusionCategory ℂ B]
    [Fintype (SimpleClass B)] [BraidedCategory A] [BraidedCategory B]
    (V : SquareFactors A) (W : SquareFactors B) (u : RibbonStructure A) (v : RibbonStructure B)

private theorem braided_of_eq (h : V.twists u = W.twists v) : IsBraidedEquivalent ℂ A B := by
  refine V.braided_product.symm.trans (IsBraidedEquivalent.trans ?_ W.braided_product)
  simp only [twists,Sym2.eq_iff,Subtype.mk.injEq] at h
  rw [← V.factor_twist u 1 (.inl rfl),← V.factor_twist u 2 (.inr rfl),
    ← W.factor_twist v 1 (.inl rfl),← W.factor_twist v 2 (.inr rfl)] at h
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact braidedCongr ((V.left.braided_iff W.left _ _).mpr a)
      ((V.right.braided_iff W.right _ _).mpr b)
  · exact (braidedCongr ((V.left.braided_iff W.right _ _).mpr a)
      ((V.right.braided_iff W.left _ _).mpr b)).trans W.braided_swap

end Standard

/-- The unordered pair of generator twists classifies the underlying braided category. -/
theorem braided_iff : IsBraidedEquivalent ℂ C D ↔ P.twists r = Q.twists s := by
  refine ⟨P.twists_eq Q r s,fun h => ?_⟩
  obtain ⟨A,c,f,t,V,e⟩ := P.braided_model
  obtain ⟨B,d,g,t',W,p⟩ := Q.braided_model
  obtain ⟨u⟩ := V.ribbon
  obtain ⟨v⟩ := W.ribbon
  rw [P.twists_eq V r u e,Q.twists_eq W s v p] at h
  exact e.trans ((V.braided_of_eq W u v h).trans p.symm)

/-- The same pair classifies ribbon equivalences, with both twists specified. -/
theorem ribbon_iff : IsRibbonEquivalent ℂ r.θ s.θ ↔ P.twists r = Q.twists s := by
  let := P.uniquePivot
  exact (r.ribbon_iff_braided_of_unique_pivot ℂ s).trans (P.braided_iff Q r s)

end SquareFactors
end CatLib.Fibonacci
