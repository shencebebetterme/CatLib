/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:51:54 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Computing additive functors on finite sums

A map out of `⊕ᵢ Xᵢ` is determined by its restrictions to the summands.
This detects full faithfulness and invertibility of natural transformations on generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveGenerators
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasFiniteBiproducts C] {ι : Type} [Fintype ι]
  (F : C ⥤ D) [F.Additive] (V : ι → C) {X Y : C} (e : X ≅ ⨁ V)
set_option backward.isDefEq.respectTransparency false
include e

/-- Bijectivity on maps `Xᵢ → Y` implies bijectivity on maps `(⊕ᵢ Xᵢ) → Y`. -/
theorem map_bijective (h : ∀ i, Function.Bijective (F.map (X := V i) (Y := Y))) :
    Function.Bijective (F.map (X := X) (Y := Y)) := by
  let s := F.mapIso e ≪≫ F.mapBiproduct V
  have incl (i : ι) : biproduct.ι (F.obj ∘ V) i ≫ s.inv =
      F.map (biproduct.ι V i ≫ e.inv) := by simp [s]
  constructor
  · intro f g eq
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    apply (h i).1
    simp [eq]
  · intro g
    choose f hf using fun i => (h i).2 ((biproduct.ι (F.obj ∘ V) i ≫ s.inv) ≫ g)
    refine ⟨e.hom ≫ biproduct.desc f, (cancel_epi s.inv).mp ?_⟩
    apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, incl, ← F.map_comp]
    simp [hf, Category.assoc]

variable {F} {G : C ⥤ D} [G.Additive]

/-- If `αᵢ : F(Xᵢ) → G(Xᵢ)` are isomorphisms, then `α` at their sum is conjugate
to `⊕ᵢ αᵢ` by the additive comparison isomorphisms. -/
theorem isIso_app (α : F ⟶ G) [∀ i, IsIso (α.app (V i))] : IsIso (α.app X) := by
  let s := F.mapIso e ≪≫ F.mapBiproduct V
  let t := G.mapIso e ≪≫ G.mapBiproduct V
  let b := biproduct.mapIso (fun i => asIso (α.app (V i)))
  have eq : α.app X = (s ≪≫ b ≪≫ t.symm).hom := by
    apply (cancel_epi s.inv).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
    apply biproduct.hom_ext'
    intro i
    simp [s, t, b]
  rw [eq]
  infer_instance

end CatLib.AdditiveGenerators
