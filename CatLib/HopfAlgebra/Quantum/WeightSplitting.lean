/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:56:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightRigid
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Simple

/-! # Splitting off two distinct simple weight modules

Nonzero maps from nonisomorphic simples have disjoint images. The
exact fiber functor then detects when their sum exhausts the target.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem mono_pair {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    [Simple X] [Simple Y] (hne : ¬ Nonempty (X ≅ Y)) (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : f ≠ 0) (hg : g ≠ 0) : Mono (biprod.desc f g) := by
  have := mono_of_nonzero_from_simple hf
  have := mono_of_nonzero_from_simple hg
  apply Preadditive.mono_of_cancel_zero
  intro A h he
  rw [biprod.desc_eq, Preadditive.comp_add, ← Category.assoc, ← Category.assoc] at he
  let u := h ≫ biprod.fst ≫ f
  let l : MonoFactorisation u := { I := X, m := f, e := h ≫ biprod.fst, fac := Category.assoc .. }
  let r : MonoFactorisation u := {
    I := Y
    m := g
    e := -(h ≫ biprod.snd)
    fac := by rw [Preadditive.neg_comp, ← eq_neg_of_add_eq_zero_left he, Category.assoc] }
  have hu : u = 0 := by
    by_contra hn
    have nz (b : MonoFactorisation u) : image.lift b ≠ 0 := by
      intro h0
      apply hn
      rw [← image.fac u, ← image.lift_fac b, h0, zero_comp, comp_zero]
    have := isIso_of_mono_of_nonzero (nz l)
    have := isIso_of_mono_of_nonzero (nz r)
    exact hne ⟨(asIso (image.lift l)).symm ≪≫ asIso (image.lift r)⟩
  have h1 : (h ≫ biprod.fst) ≫ f = 0 := (Category.assoc ..).trans hu
  rw [h1, zero_add] at he
  apply biprod.hom_ext
  · exact (cancel_mono f).mp (by simpa using h1)
  · exact (cancel_mono g).mp (by simpa using he)

variable {k ι : Type} [Field k] {D : Datum k ι}
  {X Y Z : WeightModule D}
local notation "F" => forget D ⋙ FiniteModuleRep.forget k (Specialized D)

theorem finrank_eq_of_iso (e : X ≅ Y) :
    Module.finrank k X.obj.V = Module.finrank k Y.obj.V :=
  ((F).mapIso e).toLinearEquiv.finrank_eq

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

theorem finrank_biprod (X Y : WeightModule D) :
    Module.finrank k (X ⊞ Y).obj.V = Module.finrank k X.obj.V + Module.finrank k Y.obj.V :=
  ((F).mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd X.obj.V Y.obj.V).toLinearEquiv.finrank_eq.trans
    Module.finrank_prod

theorem split_pair [Simple X] [Simple Y] (f : X ⟶ Z) (g : Y ⟶ Z) (hf : f ≠ 0) (hg : g ≠ 0)
    (hne : Module.finrank k X.obj.V ≠ Module.finrank k Y.obj.V)
    (hd : Module.finrank k X.obj.V + Module.finrank k Y.obj.V = Module.finrank k Z.obj.V) :
    Nonempty (Z ≅ X ⊞ Y) := by
  let d := biprod.desc f g
  have : Mono d := mono_pair (fun ⟨e⟩ => hne (finrank_eq_of_iso e)) f g hf hg
  have inj := (ModuleCat.mono_iff_injective ((F).map d)).mp inferInstance
  have dim : Module.finrank k ((F).obj (X ⊞ Y)) = Module.finrank k ((F).obj Z) :=
    (finrank_biprod X Y).trans hd
  have : FiniteDimensional k ((F).obj (X ⊞ Y)) := (X ⊞ Y).obj.finite
  have : FiniteDimensional k ((F).obj Z) := Z.obj.finite
  have : Epi ((F).map d) := (ModuleCat.epi_iff_surjective _).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj)
  have : Epi d := (F).epi_of_epi_map inferInstance
  have := isIso_of_mono_of_epi d
  exact ⟨(asIso d).symm⟩

end CatLib.QuantumGroup.Lusztig.WeightModule
