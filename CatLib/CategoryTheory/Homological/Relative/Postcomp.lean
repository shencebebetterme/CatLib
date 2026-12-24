/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:43:28 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Precomp

/-! # Covariance in the target of a resolved Hom complex
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Augmented
open HomologicalComplex
variable {C : Type*} [Category* C] [Preadditive C]
  (P : Augmented C) (k : Type*) [CommRing k] [Linear k C]
  {X Y Z : C} (q : Y ⟶ Z) (n : ℕ)

def postcomp : P.complex k Y ⟶ P.complex k Z where
  f m := ModuleCat.ofHom (Linear.rightComp k (P.obj (m+1)) q)
  comm' i j hij := by
    change i+1 = j at hij
    subst j
    simp only [complex, CochainComplex.of_d]
    ext t
    exact (assoc (P.d (i+1)) t q).symm

def postClass : (P.complex k Y).homology n →ₗ[k] (P.complex k Z).homology n :=
  (homologyMap (P.postcomp k q) n).hom

def postCycle (t : P.cocycles k Y n) : P.cocycles k Z n :=
  ⟨t.val ≫ q, (assoc _ _ _).symm.trans (by rw [P.closed k Y n t, zero_comp])⟩

theorem postClass_apply (t : P.cocycles k Y n) :
    P.postClass k q n (P.classOf k Y n t) = P.classOf k Z n (P.postCycle k q n t) :=
  CochainOf.map_classOf _ (P.differential_sq k Y)
    _ (P.differential_sq k Z) n (P.postcomp k q) t (P.postCycle k q n t) rfl

theorem postClass_id : P.postClass k (𝟙 X) n = LinearMap.id := by
  ext x
  obtain ⟨t, rfl⟩ := P.classOf_surjective k X n x
  rw [postClass_apply, LinearMap.id_apply]
  exact congrArg _ (Subtype.ext (comp_id t.val))

theorem postClass_comp (i : X ⟶ Y) :
    P.postClass k (i ≫ q) n = P.postClass k q n ∘ₗ P.postClass k i n := by
  ext x
  obtain ⟨t, rfl⟩ := P.classOf_surjective k X n x
  rw [LinearMap.comp_apply, postClass_apply, postClass_apply, postClass_apply]
  exact congrArg _ (Subtype.ext (assoc _ _ _).symm)

end Augmented

end CatLib
