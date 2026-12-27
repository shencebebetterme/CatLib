/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:19:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProjectiveRightExact
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-! # Detecting morphisms from projective values

An exact functor with values in projectives sends each short exact sequence
to a split one. Hence objects whose image has no nonzero map to a fixed
target form a Serre class.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Category Limits
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {C P : Type*} [Category* C] [Category* P] [Abelian C] [Abelian P]

/-- The vanishing locus for maps out of the image of a functor. -/
def noHomFrom (F : C ⥤ P) (Z : P) : ObjectProperty C :=
  fun X => ∀ f : F.obj X ⟶ Z, f = 0

theorem noHomFrom.isSerreClass (F : C ⥤ P) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (proj : ∀ X, Projective (F.obj X)) (Z : P) :
    (noHomFrom F Z).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, fun f => (F.map_isZero (isZero_zero C)).eq_of_src f 0⟩
  prop_of_mono i _ h f := by
    have se : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel i }
    let : Projective (((ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).map F).X₃) := proj (cokernel i)
    let t := (se.map_of_exact F).splittingOfProjective
    have r : F.map i ≫ t.r = 𝟙 _ := t.f_r
    rw [← id_comp f, ← r, assoc, h (t.r ≫ f), comp_zero]
  prop_of_epi p _ h f := (cancel_epi (F.map p)).mp ((h _).trans (comp_zero).symm)
  prop_X₂_of_shortExact {S} se h₁ h₃ f := by
    let : Projective ((S.map F).X₃) := proj S.X₃
    let t := (se.map_of_exact F).splittingOfProjective
    let a : F.obj S.X₂ ⟶ F.obj S.X₁ := t.r
    let b : F.obj S.X₃ ⟶ F.obj S.X₂ := t.s
    have r : a ≫ F.map S.f + F.map S.g ≫ b = 𝟙 _ := t.id
    rw [← id_comp f, ← r, Preadditive.add_comp, assoc, assoc, h₁ (F.map S.f ≫ f), h₃ (b ≫ f), comp_zero,
      comp_zero, add_zero]

/-- An exact projective-valued functor whose values on simples detect
zero objects detects zero right exact functors. -/
theorem ProjectiveEvaluation.isZero_of_no_map (k : Type*) [Field k] [IsAlgClosed k]
    [Linear k C] [FiniteAbelianCategory k C] [Linear k P]
    (F G : C ⥤ P) [F.Linear k] [G.Linear k] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (proj : ∀ X, Projective (F.obj X))
    (det : ∀ X : C, Simple X → ∀ Z : P, (∀ f : F.obj X ⟶ Z, f = 0) → IsZero Z)
    (vanish : ∀ a : F ⟶ G, a = 0) (X : C) : IsZero (G.obj X) := by
  have base (S : C) [h : Simple S] : IsZero (G.obj S) := by
    apply det S h
    intro f
    obtain ⟨a, hf⟩ := exists_natTrans_of_simple k F G proj S f
    rw [← hf, vanish a]
    rfl
  apply HasFiniteLength.induction_on (P := fun Y => IsZero (G.obj Y))
    (LocallyFinite.finite_length (k := k) X) (fun _ h => G.map_isZero h)
  intro A B Z i p w _ hc _ hz ih
  have h := isColimitCoforkMapOfIsColimit' G w hc.some
  have e := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (G.map i) (G.map p) (by rw [← G.map_comp,w,G.map_zero])) h
  exact e.isZero_X₂ (ih.eq_of_src _ _) ((base Z).eq_of_tgt _ _)

end CatLib
