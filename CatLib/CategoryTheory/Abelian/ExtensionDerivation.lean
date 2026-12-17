/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:08:08 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.CategoryTheory.Abelian.Fitting

/-!
# A nilpotent lift from a nonsplit self-extension (EGNO 4.4.1)

For a simple object `U` with cover `p : P ⟶ U`, a nonsplit self-extension
gives a nilpotent endomorphism of `P`. Precomposition takes a lift of the
top onto the bottom and annihilates every map to `U`. These are the two
steps of (4.5), without choosing a basis or assuming that `U` is split.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- A nonsplit extension with simple kernel is an essential epimorphism.
Indeed the kernel of the composite maps onto the simple kernel, since
otherwise the given map would descend to a section of the extension. -/
theorem epi_of_nonsplit_simple_kernel {S : ShortComplex C} (ex : S.ShortExact)
    [Simple S.X₁] (ns : ¬ IsSplitEpi S.g) {P : C} (v : P ⟶ S.X₂) [Epi (v ≫ S.g)] :
    Epi v := by
  have := ex.mono_f
  have := ex.epi_g
  let u := kernel.ι (v ≫ S.g)
  obtain ⟨t, ht⟩ := ex.exact.lift' (u ≫ v) (by rw [Category.assoc]; exact kernel.condition _)
  have nt : t ≠ 0 := by
    intro z
    have vanish : u ≫ v = 0 := by rw [← ht, z, zero_comp]
    let s := Abelian.epiDesc (v ≫ S.g) v vanish
    have hs : (v ≫ S.g) ≫ s = v := Abelian.comp_epiDesc _ _ _
    apply ns
    exact IsSplitEpi.mk' ⟨s, (cancel_epi (v ≫ S.g)).mp (by rw [← Category.assoc, hs, Category.comp_id])⟩
  have := epi_of_nonzero_to_simple nt
  apply Preadditive.epi_of_cancel_zero
  intro Y b hb
  have z : S.f ≫ b = 0 := (cancel_epi t).mp (by rw [← Category.assoc, ht, Category.assoc,
    hb, comp_zero, comp_zero])
  obtain ⟨a, ha⟩ := ex.exact.desc' b z
  have za : a = 0 := (cancel_epi (v ≫ S.g)).mp (by rw [Category.assoc, ha, hb, comp_zero])
  rw [← ha, za, comp_zero]

namespace IsProjectiveCover

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
    {P U V : C} [Simple U] {p : P ⟶ U} (hp : IsProjectiveCover p)

include hp k in
/-- An endomorphism of the projective cover killing its simple quotient
cannot be a unit, hence is nilpotent by Fitting's lemma. -/
theorem isNilpotent_of_comp_eq_zero (a : End P) (h : a.asHom ≫ p = 0) :
    IsNilpotent a := by
  refine ((LocallyFinite.finite_length (k := k) P).isUnit_or_isNilpotent
    (hp.indecomposable k) a).resolve_left ?_
  intro unit
  have := (isUnit_iff_isIso a).mp unit
  have := hp.epi
  exact Simple.not_isZero U (IsZero.of_epi_eq_zero (a.asHom ≫ p) h)

include hp k in
/-- EGNO 4.4.1, the nilpotent part of (4.5). Lift the cover through the
extension, then lift the bottom copy of the cover through that epimorphism. -/
theorem exists_nilpotent_lift (i : U ⟶ V) (q : V ⟶ U) (z : i ≫ q = 0)
    (ex : (ShortComplex.mk i q z).ShortExact) (ns : ¬ IsSplitEpi q) :
    ∃ (a : End P) (v : P ⟶ V), v ≫ q = p ∧ a.asHom ≫ v = p ≫ i ∧
      (∀ b : P ⟶ U, a.asHom ≫ b = 0) ∧ IsNilpotent a := by
  have := hp.projective
  have := hp.epi
  have : Epi q := ex.epi_g
  obtain ⟨v, hv⟩ := Projective.factors p q
  have : Epi (v ≫ q) := by rw [hv]; infer_instance
  have : Epi v := epi_of_nonsplit_simple_kernel ex ns v
  obtain ⟨a, ha⟩ := Projective.factors (p ≫ i) v
  have kill : a ≫ p = 0 := by
    calc
      a ≫ p = a ≫ v ≫ q := by rw [hv]
      _ = 0 := by rw [← Category.assoc, ha, Category.assoc, z, comp_zero]
  refine ⟨End.of a, v, hv, ha, ?_, hp.isNilpotent_of_comp_eq_zero k (.of a) kill⟩
  intro b
  obtain ⟨t, ht⟩ := (hp.homToSimpleEquiv k U).surjective b
  change p ≫ t = b at ht
  change a ≫ b = 0
  rw [← ht, ← Category.assoc, kill, zero_comp]

end IsProjectiveCover

end CatLib
