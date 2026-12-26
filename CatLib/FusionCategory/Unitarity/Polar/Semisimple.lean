/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:55:19 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.Model
public import CatLib.FusionCategory.Unitarity.Polar.Factorization

/-! # Polar decomposition for semisimple C*-tensor categories -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Limits

section
variable {C D : Type*} [Category* C] [Category* D]

/-- Essential surjectivity witnessed by unitary isomorphisms. -/
def UnitaryEssSurj [DaggerCategory D] (F : C ⥤ D) : Prop :=
  ∀ Y, ∃ X, ∃ i : F.obj X ≅ Y, IsUnitaryIso i

theorem unitaryEssSurj [Preadditive D] [Linear ℂ D] [CStarCategory D]
    (F : C ⥤ D) [F.EssSurj] : UnitaryEssSurj F :=
  fun Y => ⟨F.objPreimage Y,CStarCategory.phase (F.objObjPreimageIso Y),
    CStarCategory.phase_unitary _⟩

end

variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Linear ℂ C] [CStarCategory C]
    [Preadditive D] [Linear ℂ D] [CStarCategory D]

omit [CStarCategory C] in
theorem semisimple_of_sums [HasFiniteBiproducts C]
    (h : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, ScalarEnd (S i)) ∧ Nonempty (X ≅ ⨁ S)) :
    SemisimpleDagger C := by
  intro X
  obtain ⟨n,S,k,⟨e⟩⟩ := h X
  refine ⟨n,S,k,⟨{
    proj := fun i => e.hom ≫ biproduct.π S i
    incl := fun i => biproduct.ι S i ≫ e.inv
    self := fun i => by simp
    other := fun {i j} t => by simp [biproduct.ι_π_ne _ t]
    total := ?_ }⟩⟩
  simp only [Category.assoc,← Preadditive.comp_sum]
  simp only [← Category.assoc (biproduct.π S _),← Preadditive.sum_comp,biproduct.total,
    id_comp,Iso.hom_inv_id]

theorem dagger_model_unique {F G : C ⥤ D} (H : PreservesDagger F) (K : PreservesDagger G)
    (i : F ≅ G) : ∃ e : F ≅ G, ∀ X, IsUnitaryIso (e.app X) :=
  ⟨naturalPhase H K i,fun X => phase_unitary (i.app X)⟩

variable [MonoidalCategory C] [UnitaryMonoidalCategory C]
  [MonoidalCategory D] [UnitaryMonoidalCategory D]
  (h : SemisimpleDagger C) (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
include h

/-- Reutter Corollary 2.4. Only the source has to be semisimple. -/
theorem semisimple_polar : HasPolarFactorization F := by
  obtain ⟨G,i,H⟩ := SemisimpleDagger.model F h
  exact categorified_polar F G i H

/-- Uniqueness of unitary structure up to a unitary monoidal equivalence. -/
theorem semisimple_equivalence :
    ∃ (G : C ⥤ D) (_m : G.Monoidal), G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ ∧
      IsUnitary G ∧ Nonempty (F ≅ G) := by
  obtain ⟨G,m,P,i,k,u,_,_⟩ := semisimple_polar h F
  let e : F ≅ G := i ≪≫ G.rightUnitor
  let := Functor.additive_of_iso e
  exact ⟨G,m,k,inferInstance,Functor.linear_of_iso ℂ e,u,⟨e⟩⟩

end CatLib.Unitary
