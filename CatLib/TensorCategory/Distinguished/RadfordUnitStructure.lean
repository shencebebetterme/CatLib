/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:50:43 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordUnit

/-! # Realizing a comparison of tensorators as a monoidal isomorphism

If one side is already monoidal, transport along the given isomorphism
gives the other side its specified tensorator. Its unit is consequently
the canonical unit for that tensorator. The same construction applies to
the iterates of an endofunctor.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
namespace CatLib.Radford

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {F G : C ⥤ C}
  {a : Tensorator F} {b : Tensorator G}

/-- A Mathlib monoidal isomorphism with prescribed binary comparisons. -/
structure MonoidalComparison (a : Tensorator F) (b : Tensorator G) (i : F ≅ G) where
  source : F.Monoidal
  target : G.Monoidal
  source_μ : letI := source; ∀ X Y, μ F X Y = (a X Y).hom
  target_μ : letI := target; ∀ X Y, μ G X Y = (b X Y).hom
  monoidal : letI := source; letI := target; i.hom.IsMonoidal

/-- Extend a tensor-compatible isomorphism from a source which already has
a monoidal structure to the prescribed comparison on the target. -/
def MonoidalComparison.ofSource (i : F ≅ G)
    (h : ∀ X Y, (a X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (b X Y).hom)
    (M : F.Monoidal) (hm : letI := M; ∀ X Y, μ F X Y = (a X Y).hom) :
    MonoidalComparison a b i := by
  letI := M
  letI T := Functor.Monoidal.transport i
  have ht (X Y : C) : μ G X Y = (b X Y).hom := by
    rw [Functor.Monoidal.transport_μ, hm, h, ← Category.assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app, id_tensorHom_id, Category.id_comp]
  refine ⟨M, T, hm, ht, isMonoidal_of_tensor i.hom (fun X Y => ?_)⟩
  rw [hm, ht, h]

/-- The target can instead supply the known monoidal structure. -/
def MonoidalComparison.ofTarget (i : F ≅ G)
    (h : ∀ X Y, (a X Y).hom ≫ i.hom.app (X ⊗ Y) =
      (i.hom.app X ⊗ₘ i.hom.app Y) ≫ (b X Y).hom)
    (M : G.Monoidal) (hm : letI := M; ∀ X Y, μ G X Y = (b X Y).hom) :
    MonoidalComparison a b i := by
  letI := M
  letI S := Functor.Monoidal.transport i.symm
  have hs (X Y : C) : μ F X Y = (a X Y).hom := by
    rw [Functor.Monoidal.transport_μ]
    change (i.hom.app X ⊗ₘ i.hom.app Y) ≫ μ G X Y ≫ i.inv.app (X ⊗ Y) = _
    rw [hm, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine ⟨S, M, hs, hm, isMonoidal_of_tensor i.hom (fun X Y => ?_)⟩
  rw [hs, hm, h]

/-- Any unit witnesses give the same unit diagram for these actual monoidal
structures. -/
theorem MonoidalComparison.unit {i : F ≅ G} (c : MonoidalComparison a b i)
    (w : 𝟙_ C ≅ F.obj (𝟙_ C)) (w' : 𝟙_ C ≅ G.obj (𝟙_ C)) :
    (tensorUnitIso a w).hom ≫ i.hom.app (𝟙_ C) = (tensorUnitIso b w').hom := by
  let := c.source
  let := c.target
  rw [tensorUnitIso_eq_monoidal a (fun X Y => (c.source_μ X Y).symm) w,
    tensorUnitIso_eq_monoidal b (fun X Y => (c.target_μ X Y).symm) w']
  exact c.monoidal.unit

/-- Iterate a unit isomorphism, providing the witness for each power. -/
def powerUnitWitness (w : 𝟙_ C ≅ F.obj (𝟙_ C)) : (n : ℕ) → 𝟙_ C ≅ (power F n).obj (𝟙_ C)
  | 0 => Iso.refl _
  | n + 1 => w ≪≫ F.mapIso (powerUnitWitness w n)

/-- The canonical comparison of the unit for the nth power. -/
def powerUnit (a : Tensorator F) (w : 𝟙_ C ≅ F.obj (𝟙_ C)) (n : ℕ) :=
  tensorUnitIso (powerTensor a n) (powerUnitWitness w n)

/-- Iterate the actual monoidal functor structure by composition. -/
@[instance_reducible] def powerMonoidal (F : C ⥤ C) [F.Monoidal] : (n : ℕ) → (power F n).Monoidal
  | 0 => inferInstanceAs (𝟭 C).Monoidal
  | n + 1 => letI := powerMonoidal F n; inferInstanceAs (power F n ⋙ F).Monoidal

theorem powerMonoidal_μ [F.Monoidal] (a : Tensorator F) (hm : ∀ X Y, μ F X Y = (a X Y).hom)
    (n : ℕ) (X Y : C) : letI := powerMonoidal F n
    μ (power F n) X Y = (powerTensor a n X Y).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let := powerMonoidal F n
    change μ F ((power F n).obj X) ((power F n).obj Y) ≫ F.map (μ (power F n) X Y) =
      (a _ _).hom ≫ F.map (powerTensor a n X Y).hom
    rw [hm, ih]

end CatLib.Radford
