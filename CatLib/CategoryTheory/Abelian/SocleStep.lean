/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:30:55 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Coradical

/-! # Factoring through the socle and passing to the next layer

In the filtration of EGNO §1.13, a map from a semisimple object lands in the
socle. Pulling a subobject of a quotient back to the original object realizes
that subobject as the successive quotient. Both facts hold in any abelian
category and apply to the tensor filtration in Proposition 4.12.6.
-/

@[expose] public section
namespace CatLib

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- Every map from a finite direct sum of simple objects factors through the socle. -/
theorem IsSocle.factors {S : Subobject X} (h : IsSocle S) {A : C}
    (hA : IsFiniteSemisimple A) (f : A ⟶ X) :
    ∃ g : A ⟶ (S : C), g ≫ S.arrow = f := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := hA
  let j (a : Fin n) := biproduct.ι V a ≫ e.inv ≫ f
  have lift (a : Fin n) : ∃ g : V a ⟶ (S : C), g ≫ S.arrow = j a := by
    by_cases z : j a = 0
    · exact ⟨0, by rw [zero_comp, z]⟩
    have : Mono (j a) := mono_of_nonzero_from_simple z
    have le : Subobject.mk (j a) ≤ S :=
      h.1 (show Simple (Subobject.mk (j a) : C) from Simple.of_iso (Subobject.underlyingIso (j a)))
    exact ⟨Subobject.ofMkLE _ _ le, Subobject.ofMkLE_arrow le⟩
  choose g hg using lift
  refine ⟨e.hom ≫ biproduct.desc g, ?_⟩
  apply (cancel_epi e.inv).1
  apply biproduct.hom_ext'
  intro a
  simpa using hg a

/-- Given `W ⊆ X/S`, its inverse image `P ⊆ X` fits into `0 ⟶ S ⟶ P ⟶ W ⟶ 0`.
The inclusion and projection commute with the ambient inclusion and quotient maps. -/
theorem shortExact_pullback_cokernel (S : Subobject X) (W : Subobject (cokernel S.arrow)) :
    let P := (Subobject.pullback (cokernel.π S.arrow)).obj W
    ∃ (i : (S : C) ⟶ (P : C)) (p : (P : C) ⟶ (W : C)) (z : i ≫ p = 0),
      i ≫ P.arrow = S.arrow ∧ p ≫ W.arrow = P.arrow ≫ cokernel.π S.arrow ∧
      (ShortComplex.mk i p z).ShortExact := by
  let P := (Subobject.pullback (cokernel.π S.arrow)).obj W
  have sq := Subobject.isPullback (cokernel.π S.arrow) W
  obtain ⟨i, z, hi⟩ := sq.exists_lift (0 : (S : C) ⟶ (W : C)) S.arrow (by simp)
  have : Mono i := mono_of_mono_fac hi
  refine ⟨i, Subobject.pullbackπ _ W, z, hi, sq.w, { exact := ?_ }⟩
  have ex : (ShortComplex.mk _ _ (cokernel.condition S.arrow)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι' i z fun {A} a ha => ?_
  have hz : (a ≫ P.arrow) ≫ cokernel.π S.arrow = 0 := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, ha, zero_comp]
  refine ⟨ex.exact.lift _ hz, (cancel_mono P.arrow).1 ?_⟩
  rw [Category.assoc, hi]
  exact ex.exact.lift_f _ _

end CatLib
