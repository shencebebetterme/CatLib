/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.TensorCategory.PointedVecG
public import CatLib.TensorCategory.Existence

/-! # Tensor reconstruction with a chosen group of simple objects

The matrix presentation used by braided reconstruction only needs the
tensor structure. Keep the given grading group and all the chosen labels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory PointedCenter

namespace CatLib.TensorCategory.IsGroupOfSimples

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C] {G : Type*} [Group G] {x : G → C}

/-- The chosen tensor products of the simples determine a matrix model, with
the cocycle read from its associator. -/
theorem exists_vecFamily [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
    (hx : IsGroupOfSimples x) :
    ∃ P : GroupFamily k C G, P.obj = x ∧ P.vecFunctor.IsEquivalence := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsLocallyFinite.hasKernels k C
  let P : GroupFamily k C G :=
    { obj := x
      mulIso := fun a b => (hx.tensor_iso a b).some
      unitIso := (hx.unit_iso hx.simple_unit).some.symm
      exists_smul := fun g f => by
        have := hx.simple g
        obtain ⟨a, ha⟩ := exists_smul_id_eq (AdmitsLocallyFinite.bijective_algebraMap_end k (x g)) f
        exact ⟨a, ha.symm⟩
      id_ne_zero := fun g => haveI := hx.simple g; id_nonzero (x g) }
  have hzero : ∀ a b : G, a ≠ b → ∀ f : P.obj a ⟶ P.obj b, f = 0 := by
    intro a b hab f
    by_contra hf
    have : Simple (P.obj a) := hx.simple a
    have : Simple (P.obj b) := hx.simple b
    have : IsIso f := isIso_of_hom_simple hf
    exact hab (hx.eq_of_iso (asIso f))
  have hsum : ∀ Y : C, ∃ (n : ℕ) (a : Fin n → G), Nonempty (P.sumObj a ≅ Y) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
    choose a ha using fun j => hx.exists_iso (S j) (hS j)
    exact ⟨n, a, ⟨biproduct.mapIso (fun j => (ha j).some.symm) ≪≫
      (biproduct.uniqueUpToIso S hb).symm ≪≫ i.symm⟩⟩
  exact ⟨P,rfl,P.vecFunctor_isEquivalence hzero hsum⟩

/-- Reconstruction works for arbitrary object and hom universes and keeps
the prescribed labeling, without a commutativity hypothesis on the group. -/
theorem exists_vecG (hx : IsGroupOfSimples x) :
    ∃ (ω : associatorCocycles G kˣ) (F : VecG k ω ⥤ C) (_ : F.Monoidal),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        ∀ g, Nonempty (F.obj (VecG.single k ω g) ≅ x g) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨P,rfl,h⟩ := hx.exists_vecFamily (k := k)
  exact ⟨P.cocycle,P.vecFunctor,inferInstance,inferInstance,inferInstance,h,
    fun g => ⟨biproductUniqueIso fun _ : PUnit => P.obj g⟩⟩

end CatLib.TensorCategory.IsGroupOfSimples
