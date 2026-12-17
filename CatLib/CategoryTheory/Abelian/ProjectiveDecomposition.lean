/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:48:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors

/-! # Projectives as biproducts of simple covers

A morphism to a projective object in a length category is invertible if
precomposition induces bijections on maps to all simple objects. Apply this
criterion to the lifts of bases of the spaces of maps to simples. This gives
the actual projective decompositions in EGNO, Proposition 6.1.2.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]

/-- The final quotient in a composition series of a nonzero object is simple. -/
theorem HasFiniteLength.exists_epi_simple {X : C} (finite : HasFiniteLength X)
    (nz : ¬ IsZero X) : ∃ (i : SimpleClass C) (p : X ⟶ i.rep), Epi p := by
  obtain ⟨s⟩ := finite
  cases s with
  | zero h => exact (nz h).elim
  | snoc S h simple _ =>
    have := h.epi_g
    exact ⟨SimpleClass.of S.X₃, S.g ≫ (SimpleClass.repOfIso S.X₃).inv, inferInstance⟩

/-- An epimorphism can be detected by precomposition into simple targets
if the cokernel has finite length. -/
theorem epi_of_injective_precomp_simple {X Y : C} (f : X ⟶ Y)
    (finite : HasFiniteLength (cokernel f))
    (h : ∀ i : SimpleClass C, Function.Injective (fun g : Y ⟶ i.rep => f ≫ g)) : Epi f := by
  apply Abelian.epi_of_cokernel_π_eq_zero
  by_cases z : IsZero (cokernel f)
  · exact z.eq_zero_of_tgt _
  obtain ⟨i, p, hp⟩ := finite.exists_epi_simple z
  have zero : cokernel.π f ≫ p = 0 := h i (by simp)
  exact (Simple.not_isZero _ (IsZero.of_epi_eq_zero _ zero)).elim

/-- Restriction along the inclusions identifies maps from a biproduct
with families of maps from its summands. -/
def biproductHomLinearEquiv (k : Type*) [Field k] [Linear k C] {ι : Type*}
    [Finite ι] (V : ι → C) (Z : C) :
    (⨁ V ⟶ Z) ≃ₗ[k] ((i : ι) → V i ⟶ Z) where
  toFun f i := biproduct.ι V i ≫ f
  invFun f := biproduct.desc f
  left_inv f := by apply biproduct.hom_ext'; intro i; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

/-- A finite biproduct of projective objects is projective. -/
theorem projective_biproduct {ι : Type*} [Finite ι] (V : ι → C)
    [∀ i, Projective (V i)] : Projective (⨁ V) := by
  constructor
  intro X Y f g hg
  refine ⟨biproduct.desc (fun i => Projective.factorThru (biproduct.ι V i ≫ f) g), ?_⟩
  apply biproduct.hom_ext'
  intro i
  simp

variable (k : Type*) [Field k] [Linear k C]
section
variable [LocallyFinite k C]

include k in
/-- Precomposition into simples detects isomorphisms with projective target.
The epimorphism splits, and surjectivity on maps to simples forces its section
to be an epimorphism too. -/
theorem isIso_of_bijective_precomp_simple {X Y : C} [Projective Y] (f : X ⟶ Y)
    (h : ∀ i : SimpleClass C, Function.Bijective (fun g : Y ⟶ i.rep => f ≫ g)) : IsIso f := by
  have := epi_of_injective_precomp_simple f (LocallyFinite.finite_length (k := k) _)
    (fun i => (h i).1)
  let s := Projective.factorThru (𝟙 Y) f
  have hs : s ≫ f = 𝟙 Y := Projective.factorThru_comp _ _
  have : Epi s := by
    apply epi_of_injective_precomp_simple s (LocallyFinite.finite_length (k := k) _)
    intro i g g' eq
    obtain ⟨a, rfl⟩ := (h i).2 g
    obtain ⟨b, rfl⟩ := (h i).2 g'
    have : a = b := by simpa only [← Category.assoc, hs, Category.id_comp] using eq
    rw [this]
  exact ⟨s, (cancel_epi s).1 (by simp [← Category.assoc, hs]), hs⟩

namespace SimpleProjectiveCovers

variable (hs : IsSplit k C) (P : SimpleProjectiveCovers C)

include hs in
/-- The simple top of a projective cover gives
`dim Hom(Pᵢ,Xⱼ) = δᵢⱼ` in every split length category. -/
theorem finrank_hom_rep (i j : SimpleClass C) :
    Module.finrank k (P.obj i ⟶ j.rep) = if i = j then 1 else 0 := by
  rw [← ((P.isCover i).homToSimpleEquiv k j.rep).finrank_eq]
  split_ifs with h
  · subst j
    let e := AlgEquiv.ofBijective (Algebra.ofId k (End i.rep)) (hs i.rep)
    rw [← (End.linearEquiv (R := k) (X := i.rep)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
      Module.finrank_self]
  · exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e =>
      h (by simpa using SimpleClass.of_eq_iff.mpr ⟨e⟩)

variable [Finite (SimpleClass C)]

/-- The biproduct with exactly `μ i` copies of each projective cover `P.obj i`. -/
abbrev biproduct (μ : SimpleClass C → ℕ) : C :=
  ⨁ fun a : (i : SimpleClass C) × Fin (μ i) => P.obj a.1

include hs in
/-- Maps from the biproduct of covers to a simple recover the prescribed multiplicity. -/
theorem finrank_biproduct_hom_rep (μ : SimpleClass C → ℕ) (i : SimpleClass C) :
    Module.finrank k (P.biproduct μ ⟶ i.rep) = μ i := by
  let := Fintype.ofFinite (SimpleClass C)
  rw [(biproductHomLinearEquiv k (fun a : (j : SimpleClass C) × Fin (μ j) => P.obj a.1)
    i.rep).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp [P.finrank_hom_rep k hs]

/-- Lift a basis of each `Hom(Q, Xᵢ)` through the cover of `Xᵢ`. -/
def liftBasis (Q : C) [Projective Q] :
    Q ⟶ P.biproduct (fun i => Module.finrank k (Q ⟶ i.rep)) :=
  letI (i : SimpleClass C) : Epi (P.π i) := (P.isCover i).epi
  biproduct.lift (fun a : (i : SimpleClass C) × Fin (Module.finrank k (Q ⟶ i.rep)) =>
    Projective.factorThru (Module.finBasis k (Q ⟶ a.1.rep) a.2) (P.π a.1))

theorem liftBasis_surjective (Q : C) [Projective Q] (i : SimpleClass C) :
    Function.Surjective (Linear.leftComp k i.rep (P.liftBasis k Q)) := by
  let B := Module.finBasis k (Q ⟶ i.rep)
  let V := fun a : (j : SimpleClass C) × Fin (Module.finrank k (Q ⟶ j.rep)) => P.obj a.1
  intro f
  refine ⟨∑ j, B.repr f j • (biproduct.π V ⟨i,j⟩ ≫ P.π i), ?_⟩
  rw [map_sum]
  simp only [map_smul, Linear.leftComp_apply, liftBasis, V, biproduct.lift_π_assoc,
    Projective.factorThru_comp]
  exact B.sum_repr f

/-- Decompose any projective `Q` into the projective covers with multiplicities
`dim Hom(Q,Xᵢ)`. The proof uses only splitness, finite length and finitely many
simple classes in addition to the chosen covers. -/
def decomposition (hs : IsSplit k C) (Q : C) [Projective Q] :
    Q ≅ P.biproduct (fun i => Module.finrank k (Q ⟶ i.rep)) := by
  let V := fun a : (i : SimpleClass C) × Fin (Module.finrank k (Q ⟶ i.rep)) => P.obj a.1
  have : Projective (⨁ V) := projective_biproduct V
  have : IsIso (P.liftBasis k Q) := by
    apply isIso_of_bijective_precomp_simple k
    intro i
    have surj := P.liftBasis_surjective k Q i
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Linear.leftComp k i.rep (P.liftBasis k Q)) (P.finrank_biproduct_hom_rep k hs _ i)).2
        surj, surj⟩
  exact asIso (P.liftBasis k Q)

end SimpleProjectiveCovers
end

namespace SimpleProjectiveCovers
variable (P : SimpleProjectiveCovers C) [Finite (SimpleClass C)]
  [FiniteAbelianCategory k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- EGNO 6.1.2, right tensoring. In a split category the multiplicity of
`Pⱼ` in `Pᵢ ⊗ Z` counts the factors `Xᵢ` of `Xⱼ ⊗ Zᘁ`. -/
def tensorRightDecomposition (hs : IsSplit k C) (i : SimpleClass C) (Z : C)
    (s : ∀ j : SimpleClass C, ObjectCompositionSeries (j.rep ⊗ Zᘁ)) :
    P.obj i ⊗ Z ≅ P.biproduct (fun j => (s j).factors.count i) := by
  have := projective_tensor_right (P.obj i) Z
  have h (j : SimpleClass C) := P.tensorRight_coefficient k hs i j Z (s j)
  rw [← funext h]
  exact P.decomposition k hs _

/-- EGNO 6.1.2, left tensoring. The corresponding composition factors
are those of `(ᘁZ) ⊗ Xⱼ`, using the opposite duality. -/
def tensorLeftDecomposition (hs : IsSplit k C) (i : SimpleClass C) (Z : C)
    (s : ∀ j : SimpleClass C, ObjectCompositionSeries ((ᘁZ) ⊗ j.rep)) :
    Z ⊗ P.obj i ≅ P.biproduct (fun j => (s j).factors.count i) := by
  have := projective_tensor_left Z (P.obj i)
  have h (j : SimpleClass C) := P.tensorLeft_coefficient k hs i j Z (s j)
  rw [← funext h]
  exact P.decomposition k hs _

end SimpleProjectiveCovers
end CatLib
