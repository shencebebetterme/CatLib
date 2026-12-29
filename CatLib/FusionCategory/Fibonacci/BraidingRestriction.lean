/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:51:42 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.TensorFactor
public import CatLib.FusionCategory.Finiteness.Braidings
import CatLib.TensorCategory.Center.Averaging.InductionCoend.Properties

/-! # Braidings on an exact factorization with one Fibonacci factor

Naturality at the trivalent vertex makes every ambient mixed crossing
equal to the normalized crossing. The two restricted braidings then
determine all the crossings on the fixed tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory ClosedSimpleClasses
open RelativeHalfBraiding Fibonacci
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {S T : ClosedSimpleClasses ℂ C}


/-- An ambient braiding has the normalization at the trivalent vertex. -/
def Fibonacci.GeneratorCrossing.ofBraiding {A : C} (P : Split A) (T : ClosedSimpleClasses ℂ C)
    (b : BraidedCategory C) : GeneratorCrossing T P where
  β X := @BraidedCategory.braiding C _ _ b X.obj A
  naturality f := @braiding_naturality_left C _ _ b _ _ f.hom _
  tr X := by
    have h := @braiding_naturality_right C _ _ b X.obj _ _ P.tr
    rw [@braiding_tensor_right_hom C _ _ b] at h
    exact h

namespace ClosedSimpleClasses
variable (b c : BraidedCategory C)

/-- The braiding obtained by restriction to the full monoidal subcategory. -/
@[instance_reducible] def braidingRestriction (S : ClosedSimpleClasses ℂ C) (b : BraidedCategory C) :
    BraidedCategory S.Category := letI := b; inferInstance

omit [Fintype (SimpleClass C)] in
theorem eq_of_restriction (h : S.braidingRestriction b = S.braidingRestriction c)
    (X Y : S.Category) : @BraidedCategory.braiding C _ _ b X.obj Y.obj = @BraidedCategory.braiding C _ _ c X.obj Y.obj :=
  Iso.ext (congrArg (fun d : BraidedCategory S.Category =>
    (@BraidedCategory.braiding _ _ _ d X Y).hom.hom) h)

namespace ExactFactorization
variable (h : S.ExactFactorization T) (N : Numbering S.Category)
include h

include N in
theorem mixed_braiding (X : T.Category) (Y : S.Category) :
    @BraidedCategory.braiding C _ _ b X.obj Y.obj = @BraidedCategory.braiding C _ _ c X.obj Y.obj := by
  obtain ⟨P⟩ := (Split.from_table N.label N.unit N.square).2.2
  let A := (N.label 1).rep
  let := S.simple_underlying A
  let u (d : BraidedCategory C) : RelativeHalfBraiding S.property.ι X.obj :=
    letI := d
    ((RelativeCenter.positive S.property.ι).obj X.obj).2
  let v (d : BraidedCategory C) := GeneratorCrossing.ofBraiding P.underlying T d
  exact N.crossing_ext (u b) (u c) ((v b).unique h.2 A.property X _ ((v c).tr X)) Y

private theorem eq_on_products (X : C)
    (s : ∀ A : S.Category, @BraidedCategory.braiding C _ _ b X A.obj = @BraidedCategory.braiding C _ _ c X A.obj)
    (t : ∀ A : T.Category, @BraidedCategory.braiding C _ _ b X A.obj = @BraidedCategory.braiding C _ _ c X A.obj) (j : SimpleClass C) :
    @BraidedCategory.braiding C _ _ b X j.rep = @BraidedCategory.braiding C _ _ c X j.rep := by
  obtain ⟨⟨i,k⟩,⟨a,d,⟨e⟩⟩,_⟩ := h.unique j
  dsimp only at e
  have a' : @BraidedCategory.braiding C _ _ b X i.rep = @BraidedCategory.braiding C _ _ c X i.rep := s ⟨_,(S.simple_rep _).mpr a⟩
  have d' : @BraidedCategory.braiding C _ _ b X k.rep = @BraidedCategory.braiding C _ _ c X k.rep := t ⟨_,(T.simple_rep _).mpr d⟩
  apply Iso.ext
  apply (cancel_mono (e.hom ▷ X)).mp
  rw [← @braiding_naturality_right C _ _ b,← @braiding_naturality_right C _ _ c,
    @braiding_tensor_right_hom C _ _ b,@braiding_tensor_right_hom C _ _ c,a',d']

include N in
/-- No additional mixed braiding is possible, even before taking equivalence classes. -/
theorem braiding_eq (s : S.braidingRestriction b = S.braidingRestriction c)
    (t : T.braidingRestriction b = T.braidingRestriction c) : b = c := by
  have m (X : S.Category) (Y : T.Category) : @BraidedCategory.braiding C _ _ b X.obj Y.obj = @BraidedCategory.braiding C _ _ c X.obj Y.obj :=
    congrArg Iso.symm (h.mixed_braiding (@reverseBraiding C _ _ b) (@reverseBraiding C _ _ c) N Y X)
  apply braiding_ext_simples ℂ b c
  intro i
  apply CenterInduction.halfBraiding_ext
  intro Y
  change (@BraidedCategory.braiding C _ _ b i.rep Y).hom = (@BraidedCategory.braiding C _ _ c i.rep Y).hom
  apply Semisimple.map_ext_simple (tensorLeft i.rep) (IsMultifusionCategory.semisimple (k := ℂ) Y)
  intro j f
  change i.rep ◁ f ≫ _ = i.rep ◁ f ≫ _
  rw [@braiding_naturality_right C _ _ b,@braiding_naturality_right C _ _ c]
  obtain ⟨⟨a,d⟩,⟨p,q,⟨e⟩⟩,_⟩ := h.unique i
  dsimp only at e
  let A : S.Category := ⟨_,(S.simple_rep _).mpr p⟩
  let D : T.Category := ⟨_,(T.simple_rep _).mpr q⟩
  have a' : @BraidedCategory.braiding C _ _ b a.rep j.rep = @BraidedCategory.braiding C _ _ c a.rep j.rep :=
    h.eq_on_products b c A.obj (eq_of_restriction b c s A) (m A) j
  have d' : @BraidedCategory.braiding C _ _ b d.rep j.rep = @BraidedCategory.braiding C _ _ c d.rep j.rep :=
    h.eq_on_products b c D.obj (h.mixed_braiding b c N D) (eq_of_restriction b c t D) j
  have u : (@BraidedCategory.braiding C _ _ b i.rep j.rep).hom = (@BraidedCategory.braiding C _ _ c i.rep j.rep).hom := by
    apply (cancel_mono (j.rep ◁ e.hom)).mp
    rw [← @braiding_naturality_left C _ _ b,← @braiding_naturality_left C _ _ c,
      @braiding_tensor_left_hom C _ _ b,@braiding_tensor_left_hom C _ _ c,a',d']
  rw [u]

end ExactFactorization
end ClosedSimpleClasses
end CatLib
