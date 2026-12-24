/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:29:43 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Associativity

/-! # The zeroth relative Ext group and ordinary morphisms
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]
  {P Q : Augmented C}

variable (k : Type*) [CommRing k] [Linear k C]
  {Y Z : C} (P)

/-- The ordinary morphism as a cocycle in degree zero. -/
def zeroCycle (f : P.obj 0 ⟶ Y) : P.cocycles k Y 0 :=
  ⟨P.d 0 ≫ f, by
    change P.d 1 ≫ P.d 0 ≫ f = 0
    rw [← assoc, P.square, zero_comp]⟩

def zeroClass (Y : C) : (P.obj 0 ⟶ Y) →ₗ[k] (P.complex k Y).homology 0 :=
  (P.classOf k Y 0).comp
    ({ toFun := P.zeroCycle k
       map_add' := fun _ _ => Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
       map_smul' := fun _ _ => Subtype.ext (Linear.comp_smul _ _ _ _ _ _) } :
      (P.obj 0 ⟶ Y) →ₗ[k] P.cocycles k Y 0)

theorem zeroClass_apply (f : P.obj 0 ⟶ Y) :
    P.zeroClass k Y f = P.classOf k Y 0 (P.zeroCycle k f) := rfl

theorem zeroClass_id : P.zeroClass k (P.obj 0) (𝟙 _) = identityClass k P := by
  rw [zeroClass_apply, identityClass]
  exact congrArg (P.classOf k _ 0) (Subtype.ext (comp_id _))

variable {P} (hP : P.Resolves U) (hQ : Q.Resolves U)

omit [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] in
include hP in
theorem zeroClass_bijective (Y : C) : Function.Bijective (P.zeroClass k Y) := by
  let := hP.epi
  constructor
  · intro f g h
    rw [zeroClass_apply, zeroClass_apply, classOf_eq, boundary_zero, sub_eq_zero] at h
    exact (cancel_epi (P.d 0)).mp h
  · intro x
    obtain ⟨f, rfl⟩ := P.classOf_surjective k _ 0 x
    have hf : P.d 1 ≫ f.val = 0 := f.property
    obtain ⟨g, hg⟩ := (hP.exact 0).desc' f.val hf
    exact ⟨g, congrArg (P.classOf k _ 0) (Subtype.ext hg)⟩

def zeroEquiv (hP : P.Resolves U) (Y : C) :
    (P.obj 0 ⟶ Y) ≃ₗ[k] (P.complex k Y).homology 0 :=
  LinearEquiv.ofBijective _ (zeroClass_bijective k hP Y)

theorem zeroClass_comp (f : P.obj 0 ⟶ Q.obj 0) (g : Q.obj 0 ⟶ Y) :
    yoneda k hP hQ (P.zeroClass k _ f) (Q.zeroClass k _ g) =
      P.zeroClass k _ (f ≫ g) := by
  let l := hP.lifting hQ 0 _ (P.zeroCycle k f).property
  rw [zeroClass_apply, zeroClass_apply, zeroClass_apply, yoneda_classOf k hP hQ _ _ l]
  apply congrArg (P.classOf k _ 0)
  apply Subtype.ext
  change l.map 0 ≫ Q.d 0 ≫ g = P.d 0 ≫ f ≫ g
  rw [← assoc, l.start]
  exact assoc _ _ _

end CatLib.Augmented
