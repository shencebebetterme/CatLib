/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Simple objects and components of finite semisimple 2-categories.
-/
public import CatLib.CategoryTheory.Bicategory.DirectSum.ZeroComposite
public import CatLib.CategoryTheory.Linear.Semisimple
public import CatLib.CategoryTheory.Bicategory.HomModule.Condensed

@[expose] public section
/-! # Simple objects and components of finite semisimple 2-categories -/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace CatLib.TwoCategory

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A retract of a zero object is a zero object. -/
theorem isZero_of_retract {X Y : C} (h : Retract X Y) (hY : IsZero Y) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← h.retract, hY.eq_zero_of_tgt h.i, zero_comp]

variable [CatLib.HasSchurDecomposition C]

/-- In a semisimple category a nonzero morphism out of a simple object has a retraction. -/
theorem exists_retraction_of_simple {X S : C} [Simple S] {f : S ⟶ X} (hf : f ≠ 0) :
    ∃ r : X ⟶ S, f ≫ r = 𝟙 S := by
  obtain ⟨T, hT, ⟨_, p, _⟩, hp⟩ := CatLib.HasSimpleBiproducts.exists_simple_retract_of_comp_ne_zero hf
  have := CatLib.HasSchurDecomposition.isIso_of_ne_zero inferInstance inferInstance hp
  exact ⟨p ≫ inv (f ≫ p), by rw [← Category.assoc]; simp⟩

end Category

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

/-- A decomposition of an object into objects with simple identity: inclusions and projections
whose composites are identities or zero, and a biproduct presentation of the identity. -/
structure SimpleSummands (X : B) where
  /-- The number of summands. -/
  n : ℕ
  /-- The summands. -/
  obj : Fin n → B
  /-- The inclusions. -/
  ι : ∀ i, obj i ⟶ X
  /-- The projections. -/
  ρ : ∀ i, X ⟶ obj i
  /-- Each summand has a simple identity. -/
  simple : ∀ i, Simple (𝟙 (obj i))
  /-- An inclusion followed by its projection is the identity. -/
  unit : ∀ i, ι i ≫ ρ i ≅ 𝟙 (obj i)
  /-- Different summands are orthogonal. -/
  orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)
  /-- The identity as a biproduct. -/
  bicone : Bicone fun i => ρ i ≫ ι i
  /-- The bicone is a biproduct. -/
  isBilimit : bicone.IsBilimit
  /-- Its point is the identity. -/
  ptIso : bicone.pt ≅ 𝟙 X

variable (hB : IsFiniteSemisimpleTwoCategory B k)

include hB

/-- Every object of a finite semisimple 2-category is a direct sum of simple objects. -/
theorem exists_simpleSummands [IsAlgClosed k] (X : B) : Nonempty (SimpleSummands X) := by
  have := (hB.isFiniteSemisimple X X).1
  obtain ⟨n, p, b, hp, ⟨hb⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (𝟙 X)
  let e := e₀.symm
  have hsplit (i : Fin n) : ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧
      Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧ Nonempty (ρ ≫ ι ≅ p i) :=
    haveI := hp i
    hB.exists_simple_split ⟨b.ι i ≫ e.hom, e.inv ≫ b.π i, by simp⟩
  choose c ι ρ hc u f using hsplit
  let g (i : Fin n) : ρ i ≫ ι i ≅ p i := (f i).some
  let d : Bicone fun i => ρ i ≫ ι i :=
    { pt := b.pt
      π := fun i => b.π i ≫ (g i).inv
      ι := fun i => (g i).hom ≫ b.ι i
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          simp
        · simp [reassoc_of% bicone_ι_π_ne b h] }
  have hd : d.IsBilimit := isBilimitOfTotal d <| by
    simp [d, IsBilimit.total hb]
  refine ⟨{ n := n, obj := c, ι := ι, ρ := ρ, simple := hc, unit := fun i => (u i).some,
            orth := fun i j hij => ?_, bicone := d, isBilimit := hd, ptIso := e }⟩
  have hpp : IsZero (p i ≫ p j) :=
    isZero_comp_of_retract_id (b.ι i ≫ e.hom) (e.inv ≫ b.π i) (b.ι j ≫ e.hom) (e.inv ≫ b.π j)
      (by simp) (by simp) (by simp [bicone_ι_π_ne b hij])
  exact (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerLeft (ι i)
    (CatLib.TwoCategory.LocallyAdditive.isZero_whiskerRight (ρ j) hpp)).of_iso
    (whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (u i).some.symm (ι i) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (ι i) (g i)) (ρ j) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (ι i) (whiskerLeftIso (p i)
        ((ρ_ _).symm ≪≫ whiskerLeftIso (ρ j) (u j).some.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (g j) (ρ j)) ≪≫ (α_ _ _ _).symm))

end CatLib.TwoCategory
