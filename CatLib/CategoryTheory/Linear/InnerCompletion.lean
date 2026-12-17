/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:22:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedRestriction
public import CatLib.CategoryTheory.Linear.SemisimpleCriterion

/-! # Semisimplicity of the additive idempotent completion

It suffices that each arrow of the original category have an inner inverse.
A nonzero matrix coefficient of a map between indecomposable retracts
then gives a nonzero idempotent on each retract.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type*} [Category* C] [Preadditive C]
local notation "K" => Karoubi (Mat_ C)
local notation "J" => inclusion C

theorem nonzero_entry {X Y : K} (f : X ⟶ Y) (ne : f ≠ 0) :
    ∃ (x y : C) (a : (J).obj x ⟶ X) (b : Y ⟶ (J).obj y), a ≫ f ≫ b ≠ 0 := by
  by_contra! h
  apply ne
  apply (cancel_epi X.retract.r).mp
  apply (cancel_mono Y.retract.i).mp
  let e := (toKaroubi (Mat_ C)).mapIso X.X.isoBiproductEmbedding ≪≫
    (toKaroubi (Mat_ C)).mapBiproduct _
  let d := (toKaroubi (Mat_ C)).mapIso Y.X.isoBiproductEmbedding ≪≫
    (toKaroubi (Mat_ C)).mapBiproduct _
  apply (cancel_epi e.inv).mp
  apply (cancel_mono d.hom).mp
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  simpa only [Category.assoc, zero_comp, comp_zero] using!
    h (X.X.X i) (Y.X.X j)
      (biproduct.ι (fun k => (J).obj (X.X.X k)) i ≫ e.inv ≫ X.retract.r)
      (Y.retract.i ≫ d.hom ≫ biproduct.π (fun k => (J).obj (Y.X.X k)) j)

theorem schur_of_inner (inv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ g, f ≫ g ≫ f = f) :
    SchurOnIndecomposables K := by
  intro X Y ix iy f ne
  obtain ⟨x,y,a,b,nz⟩ := nonzero_entry f ne
  obtain ⟨u,hu⟩ := (J).map_surjective (a ≫ f ≫ b)
  obtain ⟨v,hv⟩ := inv u
  let w := (J).map v ≫ (J).map u ≫ (J).map v
  have r : w ≫ (J).map u ≫ w = w := by
    have t : (J).map u ≫ (J).map v ≫ (J).map u = (J).map u := by
      simpa only [Functor.map_comp] using congrArg (J).map hv
    have tv : (J).map u ≫ (J).map v ≫ (J).map u ≫ (J).map v =
        (J).map u ≫ (J).map v := by
      simpa only [Category.assoc] using congrArg (· ≫ (J).map v) t
    simp only [w, Category.assoc, tv]
  let g := b ≫ w ≫ a
  have e : a ≫ f ≫ g ≫ f ≫ b = a ≫ f ≫ b := by
    have t : (J).map u ≫ (J).map v ≫ (J).map u = (J).map u := by
      simpa only [Functor.map_comp] using congrArg (J).map hv
    have eq : (J).map u ≫ w ≫ (J).map u = (J).map u := by
      simp only [w, Category.assoc, t]
    simpa only [hu, Category.assoc, g] using eq
  let p := f ≫ g
  have hp : p ≫ p = p := by
    have rr : w ≫ a ≫ f ≫ b ≫ w = w := by
      simpa only [hu, Category.assoc] using r
    simp only [p, g, Category.assoc, reassoc_of% rr]
  rcases idempotent_trivial ix p hp with z | o
  · exact (nz (by rw [← e, ← Category.assoc f, show f ≫ g = 0 from z, zero_comp, comp_zero])).elim
  exact iso_of_left_inverse iy f ne g o

variable (k : Type*) [Field k] [Linear k C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

theorem finite_hom (X Y : K) : FiniteDimensional k (X ⟶ Y) := by
  let : FiniteDimensional k (X.X ⟶ Y.X) :=
    inferInstanceAs (FiniteDimensional k (∀ i j, X.X.X i ⟶ Y.X.X j))
  let t : (X ⟶ Y) →ₗ[k] (X.X ⟶ Y.X) :=
    { toFun f := f.f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective t fun _ _ e => Karoubi.hom_ext _ _ e

end CatLib.AdditiveEnvelope
