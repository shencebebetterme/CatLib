/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition
public import CatLib.CategoryTheory.Monoidal.Unit
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit

/-! # Direct summands of the tensor unit (EGNO 4.3.2 and 4.3.8)

Commuting endomorphisms rule out morphisms between distinct summands. Exact
tensor products imply that a subobject of the unit is tensor-idempotent.
With EGNO left duals every simple subobject of the unit therefore splits.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- Distinct summands of a biproduct presentation of the unit are orthogonal.
A matrix entry `a : V i ⟶ V j` must commute with the projector at `j`. -/
theorem tensorUnit_summands_orthogonal {n : ℕ} {V : Fin n → C} (e : 𝟙_ C ≅ ⨁ V)
    {i j : Fin n} (h : i ≠ j) (a : V i ⟶ V j) : a = 0 := by
  have comm (f g : ⨁ V ⟶ ⨁ V) : f ≫ g = g ≫ f := by
    simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom)
      (tensorUnit_comp_comm (e.hom ≫ f ≫ e.inv) (e.hom ≫ g ≫ e.inv))
  have w := comm (biproduct.π V i ≫ a ≫ biproduct.ι V j) (biproduct.π V j ≫ biproduct.ι V j)
  simpa [biproduct.ι_π_ne_assoc V h] using congrArg (fun t => biproduct.ι V i ≫ t ≫ biproduct.π V j) w

/-- EGNO 4.3.2. In an abelian monoidal category a finite-length tensor unit
is a sum of pairwise nonisomorphic indecomposable summands. -/
theorem HasFiniteLength.tensorUnit_decomposition (h : HasFiniteLength (𝟙_ C)) :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Indecomposable (V i)) ∧
      Pairwise (fun i j => ¬ Nonempty (V i ≅ V j)) ∧ Nonempty (𝟙_ C ≅ ⨁ V) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := h.exists_indecomposable_decomposition
  refine ⟨n, V, hV, ?_, ⟨e⟩⟩
  rintro i j hij ⟨a⟩
  apply (hV i).1
  rw [IsZero.iff_id_eq_zero, ← a.hom_inv_id, tensorUnit_summands_orthogonal e hij a.hom, zero_comp]

namespace MultiringCategory

variable (k : Type*) [Field k] [Linear k C]
variable [MonoidalPreadditive C] [MultiringCategory k C] {X Y : C}
include k

/-- If `X ↪ 𝟙` is killed by `q : 𝟙 ⟶ Y`, then `X ◁ q = 0`.
Postcompose with the mono `i ▷ Y` and use the unitors. -/
theorem whiskerLeft_eq_zero_of_unit_subobject (i : X ⟶ 𝟙_ C) [Mono i]
    (q : 𝟙_ C ⟶ Y) (h : i ≫ q = 0) : X ◁ q = 0 := by
  have m : Mono (i ▷ Y) := by simpa using mono_tensorHom k i (𝟙 Y)
  apply (cancel_mono (i ▷ Y)).1
  apply (cancel_mono (λ_ Y).hom).1
  rw [zero_comp, zero_comp, whisker_exchange, Category.assoc, leftUnitor_naturality,
    unitors_equal, ← Category.assoc, rightUnitor_naturality, Category.assoc, h, comp_zero]

/-- A subobject `i : X ↪ 𝟙` is tensor-idempotent via `X ◁ i : X ⊗ X ⟶ X ⊗ 𝟙`. -/
theorem isIso_whiskerLeft_unit_subobject (i : X ⟶ 𝟙_ C) [mi : Mono i] :
    IsIso (X ◁ i) := by
  let S := ShortComplex.cokernelSequence i
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i)
    mi (inferInstanceAs (Epi (cokernel.π i)))
  have ht := exact_left (k := k) X S hs
  have m : Mono (X ◁ i) := ht.mono_f
  have e : Epi (X ◁ i) := ht.exact.epi_f_iff.mpr
    (whiskerLeft_eq_zero_of_unit_subobject k i (cokernel.π i) (cokernel.condition i))
  exact isIso_of_mono_of_epi _

/-- With EGNO left duals, a simple inclusion `i : X ↪ 𝟙` admits a retraction.
Any epimorphism `t : 𝟙 ⟶ X` restricts to a nonzero endomorphism of `X`. -/
theorem isSplitMono_simple_unit_subobject [RightRigidCategory C] [Simple X]
    (i : X ⟶ 𝟙_ C) [Mono i] : IsSplitMono i := by
  obtain ⟨t, ht⟩ := exists_epi_of_simple_unit_subobject k i
  have nz : i ≫ t ≠ 0 := by
    intro h
    have eq := whiskerLeft_eq_zero_of_unit_subobject k i t h
    have ep : Epi (X ◁ t) := by simpa using epi_tensorHom k (𝟙 X) t
    have z := IsZero.of_epi_eq_zero (X ◁ t) eq
    let := isIso_whiskerLeft_unit_subobject k i
    exact Simple.not_isZero X (z.of_iso ((ρ_ X).symm ≪≫ (asIso (X ◁ i)).symm))
  let := isIso_of_hom_simple nz
  exact IsSplitMono.mk' ⟨t ≫ inv (i ≫ t), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- Under one-sided rigidity, each indecomposable subobject of the unit is simple.
A simple subobject splits off by restricting a retraction from the entire unit. -/
theorem simple_of_indecomposable_unit_subobject [RightRigidCategory C] (h : Indecomposable X)
    (i : X ⟶ 𝟙_ C) [Mono i] : Simple X := by
  obtain ⟨A, sa, j, mj⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono h.1
  obtain ⟨⟨⟨t, ht⟩⟩⟩ := isSplitMono_simple_unit_subobject k (j ≫ i)
  let s := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.cokernelSequence j)
    (ShortComplex.cokernelSequence_exact j) (i ≫ t)
    (show j ≫ i ≫ t = 𝟙 A from (Category.assoc j i t).symm.trans ht)
    (inferInstanceAs (Epi (cokernel.π j)))
  have z : IsZero (cokernel j) := (h.2 _ _ s.isoBinaryBiproduct).resolve_left (Simple.not_isZero A)
  exact Simple.of_iso (Y := A) (s.isoBinaryBiproduct ≪≫ (isoBiprodZero z).symm)

/-- EGNO 4.3.8(ii). With EGNO left duals, the unit of a multiring category is a
finite sum of pairwise nonisomorphic simples, without semisimplicity of `C`. -/
theorem tensorUnit_decomposition [RightRigidCategory C] :
    ∃ (n : ℕ) (V : Fin n → C), (∀ i, Simple (V i)) ∧
      Pairwise (fun i j => ¬ Nonempty (V i ≅ V j)) ∧ Nonempty (𝟙_ C ≅ ⨁ V) := by
  obtain ⟨n, V, hV, orth, ⟨e⟩⟩ :=
    (LocallyFinite.finite_length (k := k) (𝟙_ C)).tensorUnit_decomposition
  exact ⟨n, V, fun i => simple_of_indecomposable_unit_subobject k (hV i)
    (biproduct.ι V i ≫ e.inv), orth, ⟨e⟩⟩

end MultiringCategory
end CatLib
