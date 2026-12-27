/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies

/-! # Recovering semisimple objects from Hom dimensions -/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory CategoryTheory.Limits
universe v u

section Multiplicity

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

/-- In a semisimple locally finite category over an algebraically closed field, two objects
that receive spaces of morphisms of the same dimension from every simple object are
isomorphic. -/
theorem nonempty_iso_of_finrank_hom_eq {A B : C}
    (h : ∀ w : SimpleClass C, Module.finrank k (w.rep ⟶ A) = Module.finrank k (w.rep ⟶ B)) :
    Nonempty (A ≅ B) := by
  classical
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, hS, ⟨eA⟩⟩ :=
    HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose A)
  obtain ⟨m, T, _, hT, ⟨eB⟩⟩ :=
    HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose B)
  have hiff : ∀ (w : SimpleClass C) (X : C) [Simple X],
      SimpleClass.of X = w ↔ Nonempty (w.rep ≅ X) := by
    intro w X _
    rw [← SimpleClass.of_rep w, SimpleClass.of_eq_iff, SimpleClass.of_rep]
    exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  have hcard : ∀ w : SimpleClass C, Fintype.card {i // SimpleClass.of (S i) = w} =
      Fintype.card {j // SimpleClass.of (T j) = w} := by
    intro w
    have h1 := Semisimple.finrank_hom_of_iso_biproduct (k := k) eA w.rep
    have h2 := Semisimple.finrank_hom_of_iso_biproduct (k := k) eB w.rep
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : (Finset.univ.filter fun i => SimpleClass.of (S i) = w) =
        Finset.univ.filter fun i => Nonempty (w.rep ≅ S i) :=
      Finset.filter_congr fun i _ => hiff w (S i)
    have e2 : (Finset.univ.filter fun j => SimpleClass.of (T j) = w) =
        Finset.univ.filter fun j => Nonempty (w.rep ≅ T j) :=
      Finset.filter_congr fun j _ => hiff w (T j)
    rw [e1, e2]
    have h3 := h w
    rw [h1, h2] at h3
    convert h3
  let σ : Fin n ≃ Fin m := Equiv.ofFiberEquiv (f := fun i => SimpleClass.of (S i))
    (g := fun j => SimpleClass.of (T j)) fun w => Fintype.equivOfCardEq (hcard w)
  have hσ : ∀ i, Nonempty (T (σ i) ≅ S i) := fun i =>
    (SimpleClass.of_eq_iff).1
      (Equiv.ofFiberEquiv_map (f := fun i => SimpleClass.of (S i))
        (g := fun j => SimpleClass.of (T j)) (fun w => Fintype.equivOfCardEq (hcard w)) i)
  exact ⟨eA ≪≫ biproduct.mapIso (fun i => (hσ i).some.symm) ≪≫ biproduct.reindex σ T ≪≫
    eB.symm⟩

end Multiplicity

variable {k : Type*} [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]

/-- Morphisms into a binary biproduct: the dimension of the space of morphisms is the sum of
the dimensions for the two summands. -/
theorem finrank_hom_biprod (W X Y : C) [HasBinaryBiproduct X Y] [Module.Finite k (W ⟶ X)]
    [Module.Finite k (W ⟶ Y)] :
    Module.finrank k (W ⟶ X ⊞ Y) = Module.finrank k (W ⟶ X) + Module.finrank k (W ⟶ Y) := by
  let E : (W ⟶ X ⊞ Y) ≃ₗ[k] (W ⟶ X) × (W ⟶ Y) :=
    { toFun := fun g => (g ≫ biprod.fst, g ≫ biprod.snd)
      invFun := fun p => biprod.lift p.1 p.2
      map_add' := fun g g' => by simp [Preadditive.add_comp]
      map_smul' := fun a g => by simp [Linear.smul_comp]
      left_inv := fun g => by apply biprod.hom_ext <;> simp
      right_inv := fun p => by simp }
  rw [E.finrank_eq, Module.finrank_prod]

end CatLib.TensorCategory
