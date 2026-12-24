/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:02:52 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.CompositionSewing
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct

/-! # Multiplicity spaces of tensor products

Expanding both arguments of a tensor product gives a direct sum of triple
tensor products. The index families need only cover the two objects in
question. Neither semisimplicity nor finiteness of the whole category is
necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Category Limits MonoidalCategory
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] {I J : Type*}
  {B D : C} {V : I → C} {W : J → C}

/-- A family of pairwise nonisomorphic simples covering the constituents
of a finite semisimple object. Unused labels are allowed. -/
structure Supports (V : I → C) [∀ i, Simple (V i)] (B : C) : Prop where
  separated : ∀ i j, (V i ≅ V j) → i = j
  covers : ∀ (X : C) [Simple X] (f : X ⟶ B), f ≠ 0 → ∃ i, Nonempty (X ≅ V i)
  semisimple : IsFiniteSemisimple B

/-- Expand the target using only the given representatives. -/
theorem Supports.decomposition [∀ i, Simple (V i)] (s : Supports V B) :
    ∃ (n : ℕ) (v : Fin n → I), Nonempty (B ≅ ⨁ fun a => V (v a)) := by
  obtain ⟨n, X, hX, ⟨e⟩⟩ := s.semisimple
  have hit (a : Fin n) : ∃ i, Nonempty (X a ≅ V i) := by
    apply s.covers (X a) (biproduct.ι X a ≫ e.inv)
    exact fun h => Simple.not_isZero (X a) (IsZero.of_mono_eq_zero _ h)
  choose v hv using hit
  exact ⟨n, v, ⟨e ≪≫ biproduct.mapIso (fun a => Classical.choice (hv a))⟩⟩

variable (k : Type*) [Field k] [Linear k C]

/-- Compute the dimension after applying an additive functor by weighting
the values on the supporting simples by their multiplicities. -/
theorem Supports.finrank_map [LocallyFinite k C] [IsAlgClosed k] [Fintype I]
    [∀ i, Simple (V i)] (s : Supports V B) (F : C ⥤ C) [F.Additive] (U : C) :
    Module.finrank k (U ⟶ F.obj B) =
      ∑ i, Module.finrank k (V i ⟶ B) * Module.finrank k (U ⟶ F.obj (V i)) := by
  obtain ⟨n, v, ⟨e⟩⟩ := s.decomposition
  have schur (i j : I) : Module.finrank k (V i ⟶ V j) = if j = i then 1 else 0 := by
    split_ifs with h
    · subst j
      exact finrank_endomorphism_simple_eq_one k _
    · exact finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => h (s.separated _ _ e.symm)
  have mult (i : I) : Module.finrank k (V i ⟶ B) = ∑ a, if v a = i then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) (V i)).trans ?_
    exact Finset.sum_congr rfl fun a _ => schur _ _
  rw [hom_finrank_map_of_decomposition k e]
  simp_rw [mult, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- A pair of simple labels contributes two multiplicity spaces and one
space of maps into the tensor product of the labels. -/
abbrev TensorChannel (U B D V W : C) :=
  ((V ⟶ B) ⊗[k] (W ⟶ D)) ⊗[k] (U ⟶ V ⊗ W)

/-- The evaluation map of a channel sends `(f ⊗ₜ g) ⊗ₜ h` to `h ≫ (f ⊗ₘ g)`. -/
def tensorEval (U B D V W : C) : TensorChannel k U B D V W →ₗ[k] (U ⟶ B ⊗ D) :=
  TensorProduct.lift ((Linear.comp (S := k) U (V ⊗ W) (B ⊗ D)).flip.comp
    (TensorProduct.lift (tensorHomLinear₂ k V B W D)))

@[simp] theorem tensorEval_pure {U X Y : C} (f : X ⟶ B) (g : Y ⟶ D) (h : U ⟶ X ⊗ Y) :
    tensorEval k U B D X Y ((f ⊗ₜ[k] g) ⊗ₜ[k] h) = h ≫ (f ⊗ₘ g) := rfl

variable [Fintype I] [Fintype J]

/-- Sum the evaluations of the channels indexed by `I × J`. -/
def tensorSew (U B D : C) (V : I → C) (W : J → C) :
    (∀ a : I × J, TensorChannel k U B D (V a.1) (W a.2)) →ₗ[k] (U ⟶ B ⊗ D) :=
  ∑ a : I × J, (tensorEval k U B D (V a.1) (W a.2)).comp (LinearMap.proj a)

@[simp] theorem tensorSew_single {U : C} [DecidableEq (I × J)] (a : I × J)
    (x : TensorChannel k U B D (V a.1) (W a.2)) :
    tensorSew k U B D V W (Pi.single a x) = tensorEval k U B D (V a.1) (W a.2) x := by
  rw [tensorSew, LinearMap.sum_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Pi.single_eq_of_ne h]
  · simp

variable [∀ i, Simple (V i)] [∀ j, Simple (W j)]

/-- Expansion of the identities of both target factors gives a preimage
under evaluation, without a splitting field assumption. -/
theorem tensorSew_surjective (U : C) (s : Supports V B) (t : Supports W D) :
    Function.Surjective (tensorSew k U B D V W) := by
  obtain ⟨n, v, ⟨e⟩⟩ := s.decomposition
  obtain ⟨m, w, ⟨d⟩⟩ := t.decomposition
  let X (a : Fin n) := V (v a)
  let Y (b : Fin m) := W (w b)
  let p (a : Fin n) := e.hom ≫ biproduct.π X a
  let i (a : Fin n) := biproduct.ι X a ≫ e.inv
  let q (b : Fin m) := d.hom ≫ biproduct.π Y b
  let j (b : Fin m) := biproduct.ι Y b ≫ d.inv
  have l : ∑ a, p a ≫ i a = 𝟙 B := by
    simp only [p, i, assoc, ← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π X _),
      ← Preadditive.sum_comp, biproduct.total, id_comp, Iso.hom_inv_id]
  have r : ∑ b, q b ≫ j b = 𝟙 D := by
    simp only [q, j, assoc, ← Preadditive.comp_sum]
    simp only [← assoc (biproduct.π Y _),
      ← Preadditive.sum_comp, biproduct.total, id_comp, Iso.hom_inv_id]
  intro h
  refine ⟨∑ a, ∑ b, Pi.single (v a, w b)
    ((i a ⊗ₜ[k] j b) ⊗ₜ[k] (h ≫ (p a ⊗ₘ q b))), ?_⟩
  simp only [map_sum, tensorSew_single, tensorEval_pure, assoc, tensorHom_comp_tensorHom,
    ← Preadditive.comp_sum]
  change h ≫ (∑ a, ∑ b, tensorHomLinear₂ k B B D D (p a ≫ i a) (q b ≫ j b)) = h
  simp_rw [← map_sum, r]
  change h ≫ (∑ a, (tensorHomLinear₂ k B B D D).flip (𝟙 D) (p a ≫ i a)) = h
  rw [← map_sum, l]
  change h ≫ (𝟙 B ⊗ₘ 𝟙 D) = h
  simp

variable [LocallyFinite k C] [IsAlgClosed k]

/-- For split simples the sum of the evaluations is an isomorphism. -/
def tensorSewEquiv (U : C) (s : Supports V B) (t : Supports W D) :
    (∀ a : I × J, TensorChannel k U B D (V a.1) (W a.2)) ≃ₗ[k] (U ⟶ B ⊗ D) := by
  have surj := tensorSew_surjective k U s t
  apply LinearEquiv.ofBijective (tensorSew k U B D V W)
  refine ⟨?_, surj⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr surj
  rw [Module.finrank_pi_fintype, Fintype.sum_prod_type]
  refine Eq.trans ?_ (s.finrank_map k (tensorRight D) U).symm
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ * Module.finrank k (U ⟶ V i ⊗ D)
  rw [show Module.finrank k (U ⟶ V i ⊗ D) = _ from t.finrank_map k (tensorLeft (V i)) U,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [TensorChannel, Module.finrank_tensorProduct, mul_assoc]
  rfl

@[simp] theorem tensorSewEquiv_single {U : C} [DecidableEq (I × J)]
    (s : Supports V B) (t : Supports W D) (a : I × J)
    (x : TensorChannel k U B D (V a.1) (W a.2)) :
    tensorSewEquiv k U s t (Pi.single a x) = tensorEval k U B D (V a.1) (W a.2) x :=
  tensorSew_single k a x

end CatLib.Semisimple
