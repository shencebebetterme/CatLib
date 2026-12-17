/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:36:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleAlgebraExact
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.Grothendieck.GrothendieckEquiv

/-! # An idempotent simple right ideal and the stable radical

In the unitization of a simple nonunital algebra the augmentation ideal
is a simple module. Its own multiplication is epic. A nonzero map in
the stable radical with image in this ideal would therefore give an
epimorphism onto the ideal still in the stable radical.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits MonObj RightModules
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {U : C} [MonObj U] {I T : RightModules U}

include k in
theorem stable_onto_regular_zero (f : T ⟶ regular U) (h : InStableRadical C f)
    (nz : 𝟙 U ≠ 0) (z : 𝟙_ C ⟶ T.A) (hz : z ≫ f.f = η[U]) : False := by
  have finM := RightModules.finiteAbelian_of_preservesFiniteColimits k U
  have fin := finM.toLocallyFinite.finite_length (regular U)
  have ht : ((λ_ U).inv ≫ z ▷ U ≫ T.a) ≫ f.f = 𝟙 U := by
    rw [Category.assoc, Category.assoc, ← RightModules.hom_comm U f, ← comp_whiskerRight_assoc, hz]
    change (λ_ U).inv ≫ η[U] ▷ U ≫ μ[U] = 𝟙 U
    rw [MonObj.one_mul, Iso.inv_hom_id]
  let : Epi f.f := epi_of_epi_fac ht
  let : Epi f := @Monad.algebra_epi_of_epi _ _ (rightModuleMonad U) _ _ f this
  have zero := h.isZero_of_epi fin
  exact nz (show 𝟙 (regular U).A = 0 from
    congrArg (fun g : regular U ⟶ regular U ↦ g.f) (zero.eq_zero_of_src (𝟙 (regular U))))

include k in
theorem stable_through_ideal_zero [Simple I] (j : I ⟶ regular U)
    (ep : Epi (I.A ◁ j.f ≫ I.a)) (g : T ⟶ I) (h : InStableRadical C (g ≫ j)) :
    g = 0 := by
  by_contra hn
  have finM := RightModules.finiteAbelian_of_preservesFiniteColimits k U
  have fin := finM.toLocallyFinite.finite_length I
  let : Epi g := epi_of_nonzero_to_simple hn
  let : Epi g.f := (rightModuleMonad U).forget.map_epi g
  let f := I.A ⊴ₗ (g ≫ j) ≫ actionMap I
  have hf : InStableRadical C f := (h.translate I.A).postcomp (actionMap I)
  have e : f.f = I.A ◁ g.f ≫ I.A ◁ j.f ≫ I.a := by
    change (𝟙 I.A ⊗ₘ (g.f ≫ j.f)) ≫ I.a = _
    rw [id_tensorHom, whiskerLeft_comp, Category.assoc]
  have he : Epi f.f := by
    rw [e]
    let : Epi (I.A ◁ g.f) := (tensorLeft I.A).map_epi g.f
    exact epi_comp (I.A ◁ g.f) (I.A ◁ j.f ≫ I.a)
  let : Epi f := @Monad.algebra_epi_of_epi _ _ (rightModuleMonad U) _ _ f he
  exact Simple.not_isZero I (hf.isZero_of_epi fin)

variable [IsAlgClosed k]

include k in
/-- In a fusion category it suffices to test the stable radical on the
regular target. Every right module then becomes injective. -/
theorem injective_of_stable_regular
    (vanish : ∀ {T : RightModules U} (f : T ⟶ regular U), InStableRadical C f → f = 0)
    (I : RightModules U) : Injective I := by
  have := RightModules.finiteAbelian_of_preservesFiniteColimits k U
  have exactM : IsExactModuleAction C (RightModules U) := by
    apply exact_of_stable_radical_zero k (rightModuleMonad U).forget (fun _ _ ↦ Iso.refl _)
    intro T Q hQ f h
    let p : Q.A ⊙ₗ regular U ⟶ Q := actionMap Q
    have : Epi p := by
      have : IsSplitEpi Q.a := IsSplitEpi.mk' ⟨_, Q.unit⟩
      exact @Monad.algebra_epi_of_epi _ _ (rightModuleMonad U) _ _ p (inferInstanceAs (Epi Q.a))
    let j := Projective.factorThru (𝟙 Q) p
    have : IsSplitMono j := IsSplitMono.mk' ⟨p, Projective.factorThru_comp ..⟩
    exact h.zero_of_mono_translate Q.A j vanish
  have hI : Projective I := Projective.of_iso (λₗ[C] I)
    (exactM _ (FusionCategory.projective k (𝟙_ C)) I)
  exact (exactModule_projective_iff_injective k exactM I).mp hI

omit [IsAlgClosed k] in
/-- A module map out of the regular module is detected on the unit. -/
theorem regular_zero_of_unit (g : regular U ⟶ I) (hg : η[U] ≫ g.f = 0) : g = 0 := by
  apply Monad.Algebra.Hom.ext
  change g.f = 0
  have h : g.f ▷ U ≫ I.a = μ[U] ≫ g.f := RightModules.hom_comm U g
  apply (cancel_epi (λ_ U).hom).mp
  rw [comp_zero, ← MonObj.one_mul U, Category.assoc, ← h, ← comp_whiskerRight_assoc, hg]
  simp

include k in
/-- If the regular module splits as unit plus a simple ideal at the
level of objects and the ideal squares onto itself, the ideal contains
the unit object as a summand. No separability assumption is needed. -/
theorem invariant_of_simple_ideal [Simple I] (j : I ⟶ regular U) [Mono j]
    (ep : Epi (I.A ◁ j.f ≫ I.a)) (u : U ⟶ 𝟙_ C) (π : U ⟶ I.A)
    (total : u ≫ η[U] + π ≫ (show I.A ⟶ U from j.f) = 𝟙 U) (nz : 𝟙 U ≠ 0) :
    ∃ z : 𝟙_ C ⟶ I.A, z ≠ 0 := by
  by_contra! none
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Projective (𝟙_ C) := FusionCategory.projective k _
  let : Mono j.f := (rightModuleMonad U).forget.map_mono j
  have vanish {T : RightModules U} (f : T ⟶ regular U) (hf : InStableRadical C f) :
      f = 0 := by
    have hu : f.f ≫ u = 0 := by
      by_contra h
      let := epi_of_nonzero_to_simple h
      let z := Projective.factorThru (𝟙 _) (f.f ≫ u)
      have hz : (z ≫ f.f) ≫ u = 𝟙 _ := by
        rw [Category.assoc]
        exact Projective.factorThru_comp ..
      apply stable_onto_regular_zero k f hf nz z
      calc
        z ≫ f.f = (z ≫ f.f) ≫ 𝟙 U := (Category.comp_id _).symm
        _ = η[U] := by
          rw [← total, Preadditive.comp_add, ← Category.assoc, hz, Category.id_comp,
            ← Category.assoc (z ≫ f.f) π, none ((z ≫ f.f) ≫ π), zero_comp, add_zero]
    have he : (f.f ≫ π) ≫ j.f = f.f := by
      have h := congrArg (fun a ↦ f.f ≫ a) total
      simp only [Preadditive.comp_add, ← Category.assoc, hu, zero_comp, zero_add] at h
      exact h.trans (Category.comp_id f.f)
    let g : T ⟶ I := {
      f := f.f ≫ π
      h := by
        change (f.f ≫ π) ▷ U ≫ I.a = T.a ≫ f.f ≫ π
        apply (cancel_mono j.f).mp
        rw [Category.assoc, ← RightModules.hom_comm U j, ← comp_whiskerRight_assoc, he,
          RightModules.hom_comm U f, Category.assoc T.a, he] }
    have eq : g ≫ j = f := Monad.Algebra.Hom.ext he
    have zero := stable_through_ideal_zero k j ep g (by rw [eq]; exact hf)
    rw [← eq, zero, zero_comp]
  let : Injective I := injective_of_stable_regular k vanish I
  let r := Injective.factorThru (𝟙 I) j
  have hr : j ≫ r = 𝟙 I := Injective.comp_factorThru ..
  have h0 := regular_zero_of_unit k r (none _)
  exact id_nonzero I (by rw [← hr, h0, comp_zero])

end CatLib.Frobenius
