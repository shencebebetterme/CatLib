/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:17:28 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.OperatorCoordinates
public import CatLib.CategoryTheory.Monoidal.OperatorRepresentability
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-!
# Representing the quotient by a character radical

Choose biorthogonal coordinates on every simple `Xᵢ`. The object
`A = ⨁ i, Xᵢ^⊕mᵢ` carries a universal family whose restriction to each
summand is the corresponding column. Schur's lemma identifies maps
`Xᵢ ⟶ A` with their coefficients, and the rows recover these coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits OperatorFamily
set_option backward.isDefEq.respectTransparency false

section Assembly
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] {W : ℕ → C}
  {k : Type*} [Field k] [Linear k C] (S : OperatorSystem k W)

/-- Assemble families on a finite biproduct by precomposing with the projections. -/
theorem OperatorSystem.exists_family_on_biproduct {I : Type*} [Fintype I] (V : I → C)
    [HasBiproduct V] (a : ∀ i, OperatorFamily W (V i)) (ha : ∀ i, a i ∈ S.space _) :
    ∃ u ∈ S.space (⨁ V), ∀ i, u.pre (biproduct.ι V i) = a i := by
  classical
  refine ⟨∑ i, (a i).pre (biproduct.π V i), Submodule.sum_mem _ (fun i _ => S.pre (ha i) _),
    fun i => ?_⟩
  change preLinear k (biproduct.ι V i) _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · change ((a i).pre _).pre _ = _
    rw [pre_comp, biproduct.ι_π_self, pre_id]
  · intro j _ hj
    change ((a j).pre _).pre _ = _
    rw [pre_comp, biproduct.ι_π_ne _ hj.symm, pre_zero]
  · simp

end Assembly

namespace OperatorSystem.Character
section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
  {W : ℕ → C} {S : OperatorSystem k W} (χ : S.Character)
attribute [local instance] Abelian.hasFiniteBiproducts

section Coordinates
variable [Fintype (SimpleClass C)] (p : ∀ i : SimpleClass C, χ.Coordinates i.rep)

/-- The isotypic piece with one summand for each coordinate of `i`. -/
abbrev block (i : SimpleClass C) : C := ⨁ fun _ : Fin (p i).size => i.rep

/-- The sum of the isotypic pieces of the radical quotient. -/
abbrev representingObject : C := ⨁ χ.block p

/-- Include the `j`-th column of the `i`-th simple through its isotypic piece. -/
def column (i : SimpleClass C) (j : Fin (p i).size) : i.rep ⟶ χ.representingObject p :=
  biproduct.ι (fun _ : Fin (p i).size => i.rep) j ≫ biproduct.ι (χ.block p) i

omit [CharZero k] in
/-- Schur's lemma reduces every map out of a simple to its own block. -/
theorem column_span (i : SimpleClass C) (f : i.rep ⟶ χ.representingObject p) :
    ∃ r : Fin (p i).size → k, f = ∑ j, r j • χ.column p i j := by
  classical
  let v (i : SimpleClass C) (_ : Fin (p i).size) := i.rep
  have decomp (a : SimpleClass C) :
      f ≫ biproduct.π (χ.block p) a =
      ∑ j, (f ≫ biproduct.π (χ.block p) a ≫ biproduct.π (v a) j) ≫ biproduct.ι (v a) j := by
    simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total]
    exact congrArg (f ≫ ·) (Category.comp_id _).symm
  have off (a : SimpleClass C) (ne : a ≠ i) : f ≫ biproduct.π (χ.block p) a = 0 := by
    rw [decomp]
    refine Finset.sum_eq_zero fun j _ => ?_
    have z : f ≫ biproduct.π (χ.block p) a ≫ biproduct.π (v a) j = 0 := by
      by_contra h
      exact ne (SimpleClass.eq_of_nonzero_to_iso_rep (Iso.refl a.rep) _ h).symm
    rw [z, zero_comp]
  choose r hr using fun j => endomorphism_simple_eq_smul_id k
    (f ≫ biproduct.π (χ.block p) i ≫ biproduct.π (v i) j)
  refine ⟨r, ?_⟩
  calc
    f = ∑ a, (f ≫ biproduct.π (χ.block p) a) ≫ biproduct.ι (χ.block p) a := by
      simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id]
    _ = (f ≫ biproduct.π (χ.block p) i) ≫ biproduct.ι (χ.block p) i := by
      rw [Finset.sum_eq_single i]
      · intro a _ ne
        rw [off a ne, zero_comp]
      · simp
    _ = _ := by
      rw [decomp, Preadditive.sum_comp]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hr j, Linear.smul_comp, Category.id_comp, Linear.smul_comp]
      rfl

omit [CharZero k] in
/-- Realize all coordinate systems simultaneously on a single object of `C`. -/
theorem universal_of_coordinates :
    ∃ u : OperatorFamily W (χ.representingObject p), χ.IsUniversal u := by
  choose v hv ev using fun i => S.exists_family_on_biproduct
    (fun _ : Fin (p i).size => i.rep) (p i).col (p i).col_mem
  obtain ⟨u,hu,eu⟩ := S.exists_family_on_biproduct (χ.block p) v hv
  have eval (i : SimpleClass C) (r : Fin (p i).size → k) :
      u.pre (∑ j, r j • χ.column p i j) = ∑ j, r j • (p i).col j := by
    rw [pre_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pre_smul, column, ← pre_comp, eu, ev]
  refine ⟨u, χ.isUniversal_of_simples (IsMultifusionCategory.semisimple (k := k)) u hu ?_ ?_⟩
  · intro i a ha
    obtain ⟨r,hr⟩ := (p i).expand a ha
    exact ⟨_, (eval i r).symm ▸ hr⟩
  · intro i f g h
    obtain ⟨r,rfl⟩ := χ.column_span p i f
    obtain ⟨s,rfl⟩ := χ.column_span p i g
    rw [eval, eval] at h
    have eq : r = s := by
      funext j
      have q := (χ.equivalent_iff_cupForm i.rep).mp h _ ((p i).row_mem j)
      rwa [Coordinates.component, Coordinates.component] at q
    rw [eq]

end Coordinates

/-- Every character on a commuting system in a positive symmetric fusion
category has a representing object for its radical quotient. -/
theorem exists_universal_over (pos : IsPositiveSymmetricOver k C) :
    ∃ (A : C) (u : OperatorFamily W A), χ.IsUniversal u := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  choose p _ using fun i : SimpleClass C => χ.exists_coordinates_over pos i.rep (Simple.not_isZero _)
  exact ⟨_, χ.universal_of_coordinates p⟩

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
  {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character)
theorem exists_universal (pos : IsPositiveSymmetric C) :
    ∃ (A : C) (u : OperatorFamily W A), χ.IsUniversal u :=
  χ.exists_universal_over pos.toOver

end OperatorSystem.Character
end CatLib
