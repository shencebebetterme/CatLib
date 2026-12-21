/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:28:48 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.UnimodularModules

/-! # Recognition of an integral by a monomorphism

A monomorphism between tensor-invertible objects is an isomorphism
by length, including when the unit is not simple.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]

include k in
theorem IsTensorInvertible.iso_of_mono {X Y : C}
    (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) (f : X ⟶ Y) [Mono f] : IsIso f := by
  let := hx.isEquivalence_tensorLeft
  let := hy.isEquivalence_tensorLeft
  let s := (LocallyFinite.finite_length (k := k) (𝟙_ C)).some
  obtain ⟨u,hu⟩ := s.map_equivalence (tensorLeft X)
  obtain ⟨v,hv⟩ := s.map_equivalence (tensorLeft Y)
  let p : (tensorLeft X).obj (𝟙_ C) ⟶ (tensorLeft Y).obj (𝟙_ C) :=
    (ρ_ X).hom ≫ f ≫ (ρ_ Y).inv
  have : Mono p := by unfold p; infer_instance
  have ex : (ShortComplex.mk _ _ (cokernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_cokernel p }
  obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) (cokernel p)
  have len : v.length = u.length + t.length :=
    (congrArg Multiset.card (ObjectCompositionSeries.factors_add ex u v t)).trans (Multiset.card_add _ _)
  have : IsIso p := ex.isIso_f_iff.mpr (t.isZero_of_factors_eq_zero
    (Multiset.card_eq_zero.mp (show t.length = 0 by omega)))
  rw [show f = (ρ_ X).inv ≫ p ≫ (ρ_ Y).hom by simp [p]]
  infer_instance

namespace CentralHopf
open Augmented

variable {H : C} [MonObj H] [ComonObj H] (r : Data H) {I : C}

def Data.ofMono (t : I ⟶ H) [Mono t] (hi : IsTensorInvertible I)
    (w : Invariant r.augmentation t) : Integral r.augmentation I where
  ι := t
  mono := inferInstance
  invariant := w
  lift := by
    intro X a h
    obtain ⟨J,⟨d⟩⟩ := exists_integral r.augmentation
    obtain ⟨f,hf⟩ := d.lift t w
    let : Mono f := mono_of_mono_fac hf
    let := hi.iso_of_mono k (r.integral_invertible k d) f
    obtain ⟨g,hg⟩ := d.lift a h
    exact ⟨g ≫ inv f,by rw [assoc,← hf,IsIso.inv_hom_id_assoc,hg]⟩

end CentralHopf
end CatLib
