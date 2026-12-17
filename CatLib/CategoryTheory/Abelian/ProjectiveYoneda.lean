/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:25:11 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Restricted Yoneda on projectives

An isomorphism of representable functors restricted to the projective
objects still determines an isomorphism in an abelian category with enough
projectives. No linearity of the given bijections is necessary.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C] [EnoughProjectives C] {X Y : C}

/-- Descend the value on one projective presentation. Naturality on a
projective above its kernel gives precisely the descent condition. -/
theorem exists_hom_of_projective_yoneda
    (e : ∀ P : C, [Projective P] → (P ⟶ X) → (P ⟶ Y))
    (nat : ∀ (P Q : C) [Projective P] [Projective Q] (f : P ⟶ Q) (g : Q ⟶ X),
      e P (f ≫ g) = f ≫ e Q g) :
    ∃ i : X ⟶ Y, ∀ (P : C) [Projective P] (g : P ⟶ X), e P g = g ≫ i := by
  let p := Projective.π X
  let q := Projective.π (kernel p)
  have h : kernel.ι p ≫ e _ p = 0 := by
    apply (cancel_epi q).mp
    rw [← Category.assoc, ← nat, Category.assoc, kernel.condition, comp_zero, comp_zero]
    simpa using nat (Projective.over (kernel p)) (Projective.over X) 0 p
  refine ⟨Abelian.epiDesc p (e _ p) h, ?_⟩
  intro P hP g
  let t := Projective.factorThru g p
  have ht : t ≫ p = g := Projective.factorThru_comp g p
  rw [← ht, nat, Category.assoc, Abelian.comp_epiDesc]

/-- Projectives detect isomorphism of representable functors (EGNO 7.19.1). -/
theorem exists_iso_of_projective_yoneda
    (e : ∀ P : C, [Projective P] → (P ⟶ X) ≃ (P ⟶ Y))
    (nat : ∀ (P Q : C) [Projective P] [Projective Q] (f : P ⟶ Q) (g : Q ⟶ X),
      e P (f ≫ g) = f ≫ e Q g) :
    ∃ i : X ≅ Y, ∀ (P : C) [Projective P] (g : P ⟶ X), e P g = g ≫ i.hom := by
  obtain ⟨i, hi⟩ := exists_hom_of_projective_yoneda (fun P _ => e P) nat
  have m : Mono i := by
    constructor
    intro T a b hab
    apply (cancel_epi (Projective.π T)).mp
    apply (e _).injective
    rw [hi, hi, Category.assoc, Category.assoc, hab]
  obtain ⟨b, hb⟩ := (e _).surjective (Projective.π Y)
  have ep : Epi i := epi_of_epi_fac ((hi _ b).symm.trans hb)
  have := isIso_of_mono_of_epi i
  exact ⟨asIso i, hi⟩

end CatLib
