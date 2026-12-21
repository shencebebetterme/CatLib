/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:12:21 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeInjective
public import CatLib.CategoryTheory.Abelian.FiniteRex
public import CatLib.CategoryTheory.Abelian.FiniteQuasiFrobenius

/-! # Right exact functors between finite quasi-Frobenius categories -/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveEvaluation
open CategoryTheory Limits Category
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

theorem injective_of_separator (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C] {G : C} [Injective G] (sep : IsSeparator G)
    (X : C) [Projective X] : Injective X := by
  let t := fun _ : Fin (Module.finrank k (G ⟶ X)) => G
  let p : (⨁ t) ⟶ X := biproduct.desc (Module.finBasis k (G ⟶ X))
  let : Epi p := FiniteRightAdjoint.epi_basisDesc k G X sep
  let i := Projective.factorThru (𝟙 X) p
  have e : i ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let : Injective (⨁ t) := inferInstance
  constructor
  intro A B f g hg
  exact ⟨Injective.factorThru (f ≫ i) g ≫ p,by
    rw [← assoc,Injective.comp_factorThru,assoc,e,comp_id]⟩

universe v
variable (k : Type v) [Field k] {M N : Type*} [Category.{v} M] [Category.{v} N]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    (s : ∀ I : M, Injective I → Projective I)
    (t : ∀ P : N, Projective P → Injective P)

include s t in
theorem rex_injective (F : RightExactLinearFunctor k M N) [Projective F] : Injective F := by
  let := abelian k M N
  let := finiteAbelian k M N
  obtain ⟨P,hp,p⟩ := FiniteAbelianCategory.exists_projective_separator k (C := M)
  obtain ⟨Q,hq,q⟩ := FiniteAbelianCategory.exists_projective_separator k (C := N)
  let := t Q hq
  let := injective_probe k P s Q
  exact injective_of_separator k (probe_separator k P p q) F

include s t in
theorem rex_frobenius (F : RightExactLinearFunctor k M N) : Projective F ↔ Injective F := by
  let := abelian k M N
  let := finiteAbelian k M N
  exact ⟨fun _ => rex_injective k s t F, fun _ =>
    FiniteAbelianCategory.projective_of_injective k (fun G _ => rex_injective k s t G) F⟩

end CatLib.ProjectiveEvaluation
