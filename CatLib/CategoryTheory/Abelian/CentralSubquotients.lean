/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:27:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Fitting
public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Central characters on the constituents of an indecomposable

A central transformation vanishing on a nonzero subquotient cannot be
invertible on a finite-length object. Locality of the endomorphism ring
then forces scalar actions on simple subquotients to agree.
-/

@[expose] public section
namespace CatLib.HasFiniteLength
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] {X S T : C}

theorem isIso_of_mono (h : HasFiniteLength X) (i : X ⟶ X) [Mono i] : IsIso i := by
  by_contra hn
  obtain ⟨s,hs⟩ := h.some.exists_shorter_of_mono i hn
  exact hs.ne (congrArg Multiset.card (s.jordanHolder h.some))

/-- A central map killing a simple constituent is not a unit on the ambient object. -/
theorem central_nonunit (h : HasFiniteLength X) [Simple S] (hs : IsSubquotientOf S X)
    (f : 𝟭 C ⟶ 𝟭 C) (hf : f.app S = 0) : ¬ IsUnit (End.of (f.app X)) := by
  obtain ⟨U,i,p,hi,hp⟩ := hs
  intro hu
  have : IsIso (f.app X) := (isUnit_iff_isIso _).mp hu
  have n : f.app U ≫ i = i ≫ f.app X := (f.naturality i).symm
  have : Mono (f.app U) := mono_of_mono_fac n
  have : IsIso (f.app U) := (h.of_mono i).isIso_of_mono _
  have e : f.app U ≫ p = p ≫ f.app S := (f.naturality p).symm
  rw [hf,comp_zero] at e
  exact id_nonzero S ((cancel_epi (f.app U ≫ p)).mp (by rw [e,zero_comp,zero_comp]))

/-- Two simple subquotients of a finite-length indecomposable cannot be
separated by a central operator. -/
theorem central_scalar_eq {K : Type*} [Field K] [Linear K C] (h : HasFiniteLength X)
    (d : Indecomposable X) [Simple S] [Simple T] (hs : IsSubquotientOf S X)
    (ht : IsSubquotientOf T X) (f : 𝟭 C ⟶ 𝟭 C) {a b : K}
    (ha : f.app S = a • 𝟙 S) (hb : f.app T = b • 𝟙 T) : a = b := by
  by_contra ne
  let F : ∀ U : C, U ⟶ U := fun U => f.app U
  change F S = a • 𝟙 S at ha
  change F T = b • 𝟙 T at hb
  let g : 𝟭 C ⟶ 𝟭 C := {
    app U := (b-a)⁻¹ • (F U - a • 𝟙 U)
    naturality := by
      intro U V p
      have e : p ≫ F V = F U ≫ p := f.naturality p
      change p ≫ _ = _ ≫ p
      rw [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_sub, Preadditive.sub_comp, e,
        Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  have gs : g.app S = 0 := by
    change (b-a)⁻¹ • (F S - a • 𝟙 S) = 0
    rw [ha,sub_self,smul_zero]
  have gt : g.app T = 𝟙 T := by
    change (b-a)⁻¹ • (F T - a • 𝟙 T) = _
    rw [hb,← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ne))]
  let G : ∀ U : C, U ⟶ U := fun U => g.app U
  change G T = 𝟙 T at gt
  let r : 𝟭 C ⟶ 𝟭 C := {
    app U := 𝟙 U - G U
    naturality := by
      intro U V p
      have e : p ≫ G V = G U ≫ p := g.naturality p
      change p ≫ _ = _ ≫ p
      rw [Preadditive.comp_sub, Preadditive.sub_comp,e,Category.comp_id,Category.id_comp] }
  have rt : r.app T = 0 := by change 𝟙 T - G T = 0; rw [gt,sub_self]
  let := h.isLocalRing_end d
  have eq : End.of (G X) + (End.of (r.app X) : End X) = (1 : End X) := by
    apply End.ext
    change G X + (𝟙 X - G X) = 𝟙 X
    abel
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one eq).elim
    (h.central_nonunit hs g gs) (h.central_nonunit ht r rt)

end CatLib.HasFiniteLength
