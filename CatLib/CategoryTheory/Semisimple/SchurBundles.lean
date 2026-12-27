/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:11:23 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Vector bundles over a finite family of Schur generators

These are the multiplicity spaces before taking the additive envelope.
The inverse forms the prescribed number of copies of each generator.
-/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Module
set_option backward.isDefEq.respectTransparency false
universe v
variable {k : Type} [Field k] {I C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The vector bundle whose fiber at each label is the corresponding Hom space. -/
def homFamilyFunctor (S : I → C) (fin : ∀ i Z, Module.Finite k (S i ⟶ Z)) :
    C ⥤ (I → FGModuleCat.{v} k) :=
  Functor.pi' fun i =>
    { obj := fun Z => haveI := fin i Z; FGModuleCat.of k (S i ⟶ Z)
      map := fun {Y Z} f => haveI := fin i Y; haveI := fin i Z
        FGModuleCat.ofHom (Linear.rightComp k (S i) f)
      map_id := fun _ => FGModuleCat.hom_ext (LinearMap.ext fun u => Category.comp_id u)
      map_comp := fun f g =>
        FGModuleCat.hom_ext (LinearMap.ext fun u => (Category.assoc u f g).symm) }

namespace SchurGenerators
variable (d : SchurGenerators k I C)

/-- Multiplicity spaces of a family of Schur generators. -/
def bundle : C ⥤ (I → FGModuleCat.{v} k) :=
  homFamilyFunctor d.obj d.hom_finite

instance additive_bundle (i : I) : (d.bundle ⋙ Pi.eval _ i).Additive where
  map_add := fun {_ _ f g} => FGModuleCat.hom_ext (LinearMap.ext fun u =>
    Preadditive.comp_add _ _ _ u f g)

instance linear_bundle (i : I) : (d.bundle ⋙ Pi.eval _ i).Linear k where
  map_smul := fun f r => FGModuleCat.hom_ext (LinearMap.ext fun u => Linear.comp_smul _ _ _ u r f)

instance full_bundle : d.bundle.Full where
  map_surjective {Y Z} g := by
    obtain ⟨f,hf,_⟩ := d.existsUnique_postcomp (X := Y) (Y := Z) (fun i => (g i).hom.hom)
    exact ⟨f, funext fun i => FGModuleCat.hom_ext (LinearMap.ext (hf i))⟩

instance faithful_bundle : d.bundle.Faithful where
  map_injective {Y Z} _ _ h := d.hom_ext fun i u =>
    congrArg (fun t : d.bundle.obj Y ⟶ d.bundle.obj Z => (t i).hom.hom u) h

theorem finrank_hom (i j : I) [DecidableEq I] :
    finrank k (d.obj i ⟶ d.obj j) = if i = j then 1 else 0 := by
  split
  · subst j
    rw [← (d.endEquiv i).finrank_eq, finrank_self]
  · rename_i h
    let : Subsingleton (d.obj i ⟶ d.obj j) := subsingleton_of_forall_eq 0 (d.orthogonal h)
    exact finrank_zero_of_subsingleton

variable [Finite I] [HasFiniteBiproducts C]

theorem bundle_sum (W : I → FGModuleCat.{v} k) (n : I → ℕ)
    (hn : ∀ i, finrank k (W i) = n i) :
    Nonempty (d.bundle.obj (⨁ fun t : Σ i, Fin (n i) => d.obj t.1) ≅ W) := by
  classical
  let := Fintype.ofFinite I
  have h (i : I) : finrank k (d.bundle.obj (⨁ fun t : Σ i, Fin (n i) => d.obj t.1) i) =
      finrank k (W i) := by
    let S := fun t : Σ i, Fin (n i) => d.obj t.1
    have (j : Σ i, Fin (n i)) : Module.Finite k (d.obj i ⟶ S j) := d.hom_finite_pair _ _
    change finrank k (d.obj i ⟶ ⨁ S) = _
    rw [(Semisimple.homBiproductEquiv (k := k) S _).finrank_eq, finrank_pi_fintype, Fintype.sum_sigma]
    simp [S, d.finrank_hom, hn]
  exact ⟨CategoryTheory.Pi.isoMk fun i => (LinearEquiv.ofFinrankEq _ _ (h i)).toFGModuleCatIso⟩

instance bundle_isEquivalence : d.bundle.IsEquivalence where
  essSurj := ⟨fun W => ⟨_, d.bundle_sum W _ (fun _ => rfl)⟩⟩

theorem inverse_bundle_obj (W : I → FGModuleCat.{v} k) (n : I → ℕ)
    (w : ∀ i, Basis (Fin (n i)) k (W i)) :
    Nonempty (d.bundle.asEquivalence.inverse.obj W ≅ ⨁ fun j : Σ i, Fin (n i) => d.obj j.1) := by
  obtain ⟨e⟩ := d.bundle_sum W n (fun i => by simp [Module.finrank_eq_card_basis (w i)])
  exact ⟨d.bundle.asEquivalence.inverse.mapIso e.symm ≪≫
    d.bundle.asEquivalence.unitIso.symm.app _⟩

end SchurGenerators
end CatLib
