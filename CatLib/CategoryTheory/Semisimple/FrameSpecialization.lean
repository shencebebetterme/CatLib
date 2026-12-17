/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:34:49 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FrameCoordinates
public import CatLib.AlgebraicGeometry.RationalDensity

/-!
# Specializing algebraic matrices

Linear preimages under injective algebraic maps, inverses, and isomorphisms
between isomorphic framed objects descend to the relative algebraic closure.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple.AlgebraicFrame
open CategoryTheory MvPolynomial
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
    {X Y Z W : C} {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {D : AlgebraicFrame k Z} {E : AlgebraicFrame k W}

/-- An injective map sending algebraic matrices to algebraic matrices
also reflects this property. -/
theorem defined_of_injective (L : (X ⟶ Y) →ₗ[k] (Z ⟶ W)) (hinj : Function.Injective L)
    (hL : ∀ f, A.Defined B f → D.Defined E (L f)) {f : X ⟶ Y} (h : D.Defined E (L f)) :
    A.Defined B f := by
  classical
  let b := Module.Basis.ofSpan (A.spanning B).span
  let := FiniteDimensional.fintypeBasisIndex b
  have hb : ∀ i, A.Defined B (b i) := fun i =>
    Module.Basis.ofSpan_subset (A.spanning B).span (Set.mem_range_self i)
  obtain ⟨K, nf, z, _, hz⟩ := Affine.exists_numberField_point (fun i => b.coord i f)
    1 (by simp)
  let g := ∑ i, (z i : k) • b i
  have he : g = f := by
    apply hinj
    apply sub_eq_zero.mp
    apply D.separate E
    intro l hl
    let p := (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨l (L (b i)),hl _ (hL _ (hb i))⟩ : algebraicClosure ℚ k)) -
        MvPolynomial.C ⟨l (L f),hl _ h⟩
    have ev (t : _ → k) : aeval t p = l (L (∑ i, t i • b i) - L f) := by
      simp only [p, map_sub, map_sum, map_mul, aeval_X, aeval_C, map_smul, smul_eq_mul]
      rfl
    refine (ev (fun i => (z i : k))).symm.trans (hz p ?_)
    rw [ev]
    simp only [Module.Basis.coord_apply, b.sum_repr, sub_self, map_zero]
  rw [← he]
  exact defined_sum fun i => (hb i).smul (le_algebraicClosure ℚ k K (z i).property)

/-- Inversion preserves algebraic matrices. -/
theorem Defined.inv {e : X ≅ Y} (h : A.Defined B e.hom) : B.Defined A e.inv :=
  defined_of_injective (Linear.leftComp k X e.hom) (fun _ _ eq => (cancel_epi e.hom).mp eq)
    (fun _ hf => h.comp hf) (show A.Defined A (e.hom ≫ e.inv) by simpa using A.defined_id)

private theorem specialize_product {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    {x y : σ → k} (spec : ∀ p : MvPolynomial σ (algebraicClosure ℚ k),
      aeval x p = 0 → aeval y p = 0) (a : ι → σ) (c : κ → σ)
    (b : ι → (X ⟶ Y)) (d : κ → (Y ⟶ X))
    (hb : ∀ i, A.Defined B (b i)) (hd : ∀ j, B.Defined A (d j))
    (h : (∑ i, x (a i) • b i) ≫ (∑ j, x (c j) • d j) = 𝟙 X) :
    (∑ i, y (a i) • b i) ≫ (∑ j, y (c j) • d j) = 𝟙 X := by
  apply sub_eq_zero.mp
  apply A.separate A
  intro f hf
  let p : MvPolynomial σ (algebraicClosure ℚ k) :=
    (∑ j, ∑ i, MvPolynomial.X (c j) * (MvPolynomial.X (a i) *
      MvPolynomial.C ⟨f (b i ≫ d j), hf _ ((hb i).comp (hd j))⟩)) -
    MvPolynomial.C ⟨f (𝟙 X), hf _ A.defined_id⟩
  have ev (t : σ → k) : aeval t p =
      f ((∑ i, t (a i) • b i) ≫ (∑ j, t (c j) • d j) - 𝟙 X) := by
    simp only [p, map_sub, map_sum, map_mul, aeval_X, aeval_C, Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.comp_smul, Linear.smul_comp, map_smul, smul_eq_mul,
      Finset.mul_sum]
    rfl
  exact (ev y).symm.trans (spec p (by rw [ev, h, sub_self, map_zero]))

/-- Isomorphic objects have algebraically isomorphic frames. -/
theorem exists_defined_iso (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) (e : X ≅ Y) :
    ∃ u : X ≅ Y, A.Defined B u.hom := by
  classical
  let b := Module.Basis.ofSpan (A.spanning B).span
  let d := Module.Basis.ofSpan (B.spanning A).span
  let := FiniteDimensional.fintypeBasisIndex b
  let := FiniteDimensional.fintypeBasisIndex d
  have hb : ∀ i, A.Defined B (b i) := fun i =>
    Module.Basis.ofSpan_subset (A.spanning B).span (Set.mem_range_self i)
  have hd : ∀ i, B.Defined A (d i) := fun i =>
    Module.Basis.ofSpan_subset (B.spanning A).span (Set.mem_range_self i)
  let x := Sum.elim (fun i => b.coord i e.hom) (fun j => d.coord j e.inv)
  obtain ⟨K, nf, z, _, hz⟩ := Affine.exists_numberField_point x 1 (by simp)
  let u : X ≅ Y := {
    hom := ∑ i, (z (.inl i) : k) • b i
    inv := ∑ j, (z (.inr j) : k) • d j
    hom_inv_id := specialize_product hz Sum.inl Sum.inr b d hb hd
      (by simp [x, Module.Basis.coord_apply])
    inv_hom_id := specialize_product hz Sum.inr Sum.inl d b hd hb
      (by simp [x, Module.Basis.coord_apply]) }
  exact ⟨u, defined_sum fun i =>
    (hb i).smul (le_algebraicClosure ℚ k K (z (.inl i)).property)⟩

end CatLib.Semisimple.AlgebraicFrame
