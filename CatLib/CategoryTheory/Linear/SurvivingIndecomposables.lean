/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:37:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.LiftRetracts
public import CatLib.CategoryTheory.Abelian.Finite

/-! # Surviving indecomposable objects

A full additive functor out of an idempotent-complete Hom-finite category
sends indecomposables to simple objects or zero if the target is semisimple.
Two surviving indecomposables with isomorphic images are isomorphic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [HasBinaryBiproducts C] [IsIdempotentComplete C] [Linear k C]
    [Abelian D] {X Z : C} [FiniteDimensional k (End X)] (F : C ⥤ D) [F.Full] [F.Additive]

include k in
theorem image_simple_or_zero (h : Indecomposable X) (ss : IsFiniteSemisimple (F.obj X)) :
    Simple (F.obj X) ∨ IsZero (F.obj X) := by
  classical
  by_cases z : IsZero (F.obj X)
  · exact Or.inr z
  left
  obtain ⟨n,V,s,⟨e⟩⟩ := ss
  have pos : Nonempty (Fin n) := by
    by_contra! empty
    apply z
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono e.hom).mp
    exact biproduct.hom_ext _ _ (fun i => isEmptyElim i)
  obtain ⟨i⟩ := pos
  let := s i
  let j := biproduct.ι V i ≫ e.inv
  let r := e.hom ≫ biproduct.π V i
  have jr : j ≫ r = 𝟙 _ := by simp [j,r]
  have idem : (r ≫ j) ≫ r ≫ j = r ≫ j := by
    rw [Category.assoc, ← Category.assoc j, jr, Category.id_comp]
  rcases image_idempotent_trivial k F h _ idem with zero | one
  · exfalso
    apply id_nonzero (V i)
    have bad := congrArg (fun u => j ≫ u ≫ r) zero
    simpa only [Category.assoc, jr, Category.comp_id, zero_comp, comp_zero] using bad
  · exact Simple.of_iso (show F.obj X ≅ V i from ⟨r,j,one,jr⟩)

omit [F.Full] in
include k in
/-- A nonzero idempotent in the image of an indecomposable detects an
invertible endomorphism upstairs. -/
theorem isIso_of_image_identity (h : Indecomposable X) (nz : ¬ IsZero (F.obj X))
    (f : X ⟶ X) (e : F.map f = 𝟙 _) : IsIso f := by
  obtain ⟨n,a,hn,r,s⟩ := exists_regular_power k (End.of f)
  let b := End.of f ^ n
  have unit : F.mapEnd X b = 1 := by
    have v : F.mapEnd X (End.of f) = 1 := End.ext e
    rw [show b = _ from rfl, map_pow, v, one_pow]
  have idem : IsIdempotentElem (b*a) := show b*a*(b*a) = b*a by rw [← mul_assoc, r]
  have ba : b*a = 1 := by
    rcases idempotent_trivial h (b*a).asHom (congrArg End.asHom idem.eq) with q | q
    · have zero : b = 0 := by
        have v : b*a = 0 := End.ext q
        change b*a*b = b at r
        rw [v,zero_mul] at r
        exact r.symm
      apply False.elim
      apply nz
      rw [IsZero.iff_id_eq_zero]
      change (1 : End (F.obj X)).asHom = 0
      rw [← unit,zero]
      exact F.map_zero _ _
    · exact End.ext q
  have ab : a*b = 1 := by
    have idem' : IsIdempotentElem (a*b) := by
      change a*b*(a*b) = a*b
      rw [← mul_assoc, mul_assoc a b, ba, mul_one]
    rcases idempotent_trivial h (a*b).asHom (congrArg End.asHom idem'.eq) with q | q
    · have z : a*b = 0 := End.ext q
      have v : b = 0 := by rw [← one_mul b, ← ba, mul_assoc, z, mul_zero]
      apply False.elim
      apply h.1
      rw [IsZero.iff_id_eq_zero]
      exact congrArg End.asHom (show (1 : End X) = 0 by rw [← ba, v, zero_mul])
    · exact End.ext q
  have un : IsUnit b := ⟨⟨b,a,ba,ab⟩,rfl⟩
  exact (isUnit_iff_isIso (End.of f)).mp ((isUnit_pow_iff hn).mp un)

include k in
theorem iso_of_image_iso [FiniteDimensional k (End Z)] (h : Indecomposable X)
    (j : Indecomposable Z) (nz : ¬ IsZero (F.obj X)) (e : F.obj X ≅ F.obj Z) :
    Nonempty (X ≅ Z) := by
  obtain ⟨f,hf⟩ := F.map_surjective e.hom
  obtain ⟨g,hg⟩ := F.map_surjective e.inv
  have left := isIso_of_image_identity k F h nz (f ≫ g) (by rw [F.map_comp,hf,hg,e.hom_inv_id])
  have right := isIso_of_image_identity k F j (fun z => nz (z.of_iso e)) (g ≫ f)
    (by rw [F.map_comp,hf,hg,e.inv_hom_id])
  have := mono_of_mono f g
  have : IsIso f := by
    refine ⟨inv (g ≫ f) ≫ g, ?_, by simp⟩
    apply (cancel_mono f).mp
    simp
  exact ⟨asIso f⟩

end CatLib
