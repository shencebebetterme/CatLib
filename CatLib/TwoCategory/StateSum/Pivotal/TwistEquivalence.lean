/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:02:01 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Twist

/-! # The two formulations of the open ribbon equation

When the transported cup and cap satisfy the two triangle equations,
cancellation of the twists is equivalent to agreement with the mate
of the opposite twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Ambi
open CategoryTheory Bicategory
variable {B : Type*} [Bicategory B] {X Y : B} {p : X ⟶ Y} {r : Y ⟶ X}
    (a : Ambi p) (b : Ambi r)

private theorem detect_cup {j l : a.star ⟶ r}
    (e : a.out.unit ≫ p ◁ j = a.out.unit ≫ p ◁ l) : j = l := by
  have t (v : a.star ⟶ r) : a.out.homEquiv₁ (a.out.unit ≫ p ◁ v) =
      (ρ_ _).hom ≫ v := by
    rw [Bicategory.Adjunction.homEquiv₁_apply, whiskerLeft_comp]
    calc
      _ = rightZigzag a.out.unit a.out.counit ≫ (λ_ _).hom ≫ v := by
        simp only [rightZigzag, bicategoricalComp]
        rw [Category.assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        bicategory
      _ = _ := by rw [a.out.right_triangle]; simp
  exact (cancel_epi (ρ_ _).hom).mp ((t j).symm.trans ((congrArg _ e).trans (t l)))

private theorem detect_cap {j l : r ⟶ a.star}
    (e : j ▷ p ≫ a.out.counit = l ▷ p ≫ a.out.counit) : j = l := by
  have t (v : r ⟶ a.star) : a.out.homEquiv₂ (v ▷ p ≫ a.out.counit) =
      v ≫ (λ_ _).inv := by
    rw [Bicategory.Adjunction.homEquiv₂_apply, comp_whiskerRight]
    calc
      _ = v ≫ (ρ_ _).inv ≫ rightZigzag a.out.unit a.out.counit := by
        rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
        simp only [rightZigzag, bicategoricalComp]
        bicategory
      _ = _ := by rw [a.out.right_triangle]; simp
  exact (cancel_mono (λ_ _).inv).mp ((t j).symm.trans ((congrArg _ e).trans (t l)))

/-- A right adjoint of `p` is unique. Thus the mate of the opposite
twist is exactly the inverse to the open cap comparison. -/
theorem ribbon_iff (J : Bicategory.Adjunction p r)
    (K : Bicategory.Adjunction r p) :
    a.Ribbon K.unit b J.unit ↔ a.over K.unit ≫ a.under J.counit = 𝟙 a.star := by
  refine ⟨fun h => h.cancel J.left_triangle, fun h => ?_⟩
  let c : Ambi p := ⟨r, J, K⟩
  have e : a.under J.counit = conjugateEquiv J a.out (𝟙 p) := by
    apply a.detect_cap
    rw [under_counit]
    simpa only [whiskerLeft_id, Category.id_comp] using a.cap c (𝟙 p)
  have k : conjugateEquiv a.out b.back (b.over J.unit) = conjugateEquiv a.out J (𝟙 p) := by
    apply a.detect_cup
    exact ((b.flip.cup a _).symm.trans (b.unit_over J.unit)).trans
      (by simpa only [id_whiskerRight, Category.comp_id] using c.cup a (𝟙 p))
  rw [e] at h
  change a.over K.unit = _
  rw [k]
  have inv' := conjugateEquiv_comp J a.out J (𝟙 p) (𝟙 p)
  simp only [Category.id_comp, Bicategory.conjugateEquiv_id] at inv'
  have v := congrArg (· ≫ conjugateEquiv a.out J (𝟙 p)) h
  simpa only [Category.assoc, inv', Category.comp_id, Category.id_comp] using v

end CatLib.TwoCategory.StateSum.Ambi
