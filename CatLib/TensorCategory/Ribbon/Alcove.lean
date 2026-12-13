module

public import CatLib.TensorCategory.Ribbon.NegligibleIdeal
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! # The alcove and the trace quotient

These statements apply to a summand-closed family inside a locally finite
abelian ribbon category. Only the ambient category is required to be abelian.
The representation-theoretic inputs are the indecomposable classification
and the dimensions on and off the open alcove (BK 3.3.9 and 3.3.13).
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [LocallyFinite ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {Λ : Type*} {r : RibbonStructure C}

/-- Hypotheses on the indecomposables in a family of tilting objects.
`scalar` extracts the scalar of an endomorphism of the tensor unit. -/
structure AlcoveData (r : RibbonStructure C) (Λ : Type*) where
  /-- The chosen summand-closed family. -/
  tilting : C → Prop
  /-- Objects indexed by dominant weights. -/
  T : Λ → C
  /-- Open alcove in the dominant weights. -/
  inside : Λ → Prop
  /-- Taking a direct summand preserves membership. -/
  retract : ∀ {X Y}, tilting X → ∀ (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y → tilting Y
  /-- Every label indexes an indecomposable. -/
  indec : ∀ l, Indecomposable (T l)
  /-- All indecomposables in the family are accounted for. -/
  classify : ∀ X, tilting X → Indecomposable X → ∃ l, Nonempty (X ≅ T l)
  /-- Scalar extraction on the unit. -/
  scalar : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] ℂ
  /-- Positive dimension in the open alcove. -/
  positive : ∀ l, inside l → ∃ d : ℝ, 0 < d ∧ scalar (r.trace (𝟙 (T l))).asHom = d
  /-- Vanishing dimension on the remaining weights. -/
  outside : ∀ l, ¬inside l → (r.trace (𝟙 (T l))).asHom = 0

namespace AlcoveData
variable (d : AlcoveData r Λ)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Krull–Schmidt in the ambient category followed by classification of
the summands. The function `a` is allowed to repeat weights. -/
theorem decompose {X : C} (hx : d.tilting X) :
    ∃ n : ℕ, ∃ a : Fin n → Λ, Nonempty (X ≅ ⨁ fun i => d.T (a i)) := by
  obtain ⟨n,V,h,⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := ℂ) X).exists_indecomposable_decomposition
  have hv (i : Fin n) : d.tilting (V i) :=
    d.retract hx (biproduct.ι V i ≫ e.inv) (e.hom ≫ biproduct.π V i) (by simp)
  choose a ha using fun i => d.classify (V i) (hv i) (h i)
  exact ⟨n,a,⟨e ≪≫ biproduct.mapIso fun i => (ha i).some⟩⟩

omit [LocallyFinite ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An indecomposable dies exactly off the open alcove. -/
theorem vanishes (l : Λ) : (r.trace (𝟙 (d.T l))).asHom = 0 ↔ ¬d.inside l := by
  refine ⟨fun z hl => ?_, d.outside l⟩
  obtain ⟨a,ha,h⟩ := d.positive l hl
  rw [z, map_zero] at h
  exact ha.ne' (Complex.ofReal_eq_zero.mp h.symm)

/-- BK 3.3.16. A tilting object is negligible exactly when it is isomorphic
to a sum of outside weights, including the empty sum. -/
theorem negligible_iff {X : C} (hx : d.tilting X) :
    NegligibleObject r X ↔ ∃ n : ℕ, ∃ a : Fin n → Λ,
      (∀ i, ¬d.inside (a i)) ∧ Nonempty (X ≅ ⨁ fun i => d.T (a i)) := by
  constructor
  · intro h
    obtain ⟨n,a,⟨e⟩⟩ := d.decompose hx
    have z := (negligibleObject_biproduct_iff ℂ r (fun i => d.indec (a i))).mp
      (h.of_retract e.inv e.hom e.inv_hom_id)
    exact ⟨n,a,fun i => (d.vanishes _).mp (z i),⟨e⟩⟩
  · rintro ⟨n,a,out,⟨e⟩⟩
    have z := (negligibleObject_biproduct_iff ℂ r (fun i => d.indec (a i))).mpr
      (fun i => d.outside _ (out i))
    exact z.of_retract e.hom e.inv e.hom_inv_id

/-- A tilting object has nonnegative real dimension. The dimension is
strictly positive precisely when the object survives the trace quotient. -/
theorem dimension {X : C} (hx : d.tilting X) :
    ∃ a : ℝ, 0 ≤ a ∧ d.scalar (r.trace (𝟙 X)).asHom = a ∧
      (0 < a ↔ ¬ IsZero ((r.toBraidingTwist.toPivotal.cyclicTrace ℂ).project.obj X)) := by
  obtain ⟨n,l,⟨e⟩⟩ := d.decompose hx
  let V (i : Fin n) := d.T (l i)
  let t := r.toBraidingTwist.toPivotal.cyclicTrace ℂ
  have v (i : Fin n) : ∃ a : ℝ, 0 ≤ a ∧ d.scalar (t.tr (V i) (𝟙 _)) = a := by
    by_cases hi : d.inside (l i)
    · obtain ⟨a,h,q⟩ := d.positive _ hi
      exact ⟨a,h.le,q⟩
    · refine ⟨0,le_rfl,?_⟩
      change d.scalar (r.trace (𝟙 (d.T (l i)))).asHom = _
      rw [d.outside _ hi, map_zero, Complex.ofReal_zero]
  choose a ha va using v
  have eq : d.scalar (r.trace (𝟙 X)).asHom = ((∑ i, a i : ℝ) : ℂ) := by
    change d.scalar (t.tr X (𝟙 X)) = _
    rw [← e.hom_inv_id, t.cyclic, e.inv_hom_id, ← biproduct.total, map_sum, map_sum,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [t.cyclic, biproduct.ι_π_self]
    exact va i
  have nn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ha i)
  refine ⟨_,nn,eq,?_⟩
  rw [isZero_project_iff_negligible, lt_iff_le_and_ne, and_iff_right nn, ne_eq, not_iff_not]
  constructor
  · intro z
    have az := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp z.symm
    have ng := (negligibleObject_biproduct_iff ℂ r (fun i => d.indec (l i))).mpr (by
      intro i
      apply d.scalar.injective
      rw [map_zero]
      exact (va i).trans (by rw [az i (Finset.mem_univ _), Complex.ofReal_zero]))
    exact ng.of_retract e.hom e.inv e.hom_inv_id
  · intro ng
    rw [ng (𝟙 X),map_zero] at eq
    exact (Complex.ofReal_eq_zero.mp eq.symm).symm

private def splitSum {I J : Type} [Fintype I] [Fintype J] (V : I ⊕ J → C) :
    (⨁ V) ≅ (⨁ fun i => V (Sum.inl i)) ⊞ (⨁ fun j => V (Sum.inr j)) where
  hom := biproduct.desc (fun a => match a with
    | .inl i => biproduct.ι (fun i => V (Sum.inl i)) i ≫ biprod.inl
    | .inr j => biproduct.ι (fun j => V (Sum.inr j)) j ≫ biprod.inr)
  inv := biprod.desc (biproduct.desc fun i => biproduct.ι V (Sum.inl i))
    (biproduct.desc fun j => biproduct.ι V (Sum.inr j))
  hom_inv_id := by apply biproduct.hom_ext'; intro a; cases a <;> simp
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro i <;> simp

/-- Separate the alcove summands before quotienting. In particular one can
apply this to `X = Vλ ⊗ Vμ` as soon as tensor closure has been established.
The complement is negligible, a stronger conclusion than dimension zero. -/
theorem split {X : C} (hx : d.tilting X) :
    ∃ (I : Type) (_inst : Fintype I) (a : I → Λ) (Z : C), (∀ i, d.inside (a i)) ∧
      NegligibleObject r Z ∧ Nonempty (X ≅ (⨁ fun i => d.T (a i)) ⊞ Z) := by
  obtain ⟨n,l,⟨e⟩⟩ := d.decompose hx
  let P (i : Fin n) := d.inside (l i)
  let I := {i // P i}
  let J := {i // ¬P i}
  let b : I ⊕ J ≃ Fin n := Equiv.sumCompl P
  let V := fun i => d.T (l i)
  let W := fun i => V (b i)
  let re : (⨁ W) ≅ (⨁ V) := biproduct.whiskerEquiv b (fun i => Iso.refl _)
  refine ⟨I, inferInstance, fun i => l i.val, ⨁ fun j : J => V j.val, fun i => i.property,
    ?_, ⟨e ≪≫ re.symm ≪≫ splitSum W⟩⟩
  exact (negligibleObject_biproduct_iff ℂ r (fun j : J => d.indec (l j.val))).mpr
    (fun j => d.outside _ j.property)

end AlcoveData
end CatLib
end
