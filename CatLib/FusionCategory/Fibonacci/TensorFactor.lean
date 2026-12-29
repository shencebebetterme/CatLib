/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:29:10 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.FactorInterchange
public import CatLib.FusionCategory.Fibonacci.GeneratorCrossing
public import CatLib.FusionCategory.Fibonacci.RelativeCrossing

/-! # Splitting off a Fibonacci factor without assuming a braiding

In an exact factorization one Fibonacci generator suffices. The other
factor must commute with this generator on simple classes. The coherence
of the interchange follows from the trivalent channel and the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory DeligneTensorProduct Fibonacci
open Category Limits
open scoped Classical goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [CategoryTheory.Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses ℂ C} (N : Numbering S.Category)
local notation "A" => SimpleClass.rep (N.label 1)

/-- An exchange on simple objects extends to a coherent interchange. -/
theorem fibonacci_interchange (d : ∀ i, S.mem i → T.mem i → i = fusionUnitClass ℂ)
    (comm : ∀ X : T.Category, Simple X → Nonempty (X.obj ⊗ (A).obj ≅ (A).obj ⊗ X.obj)) :
    Nonempty (S.FactorInterchange T) := by
  obtain ⟨P⟩ := (Split.from_table N.label N.unit N.square).2.2
  let := S.simple_underlying A
  have fp : fusionFPDim ℂ (A).obj = φ := (S.fpDim_obj _).symm.trans N.generatorFPDim
  obtain ⟨b⟩ := GeneratorCrossing.exists_of_commutes (P := P.underlying) d (A).property fp comm
  choose m hm using fun X : T.Category => N.extend_crossing P (b.β X) (b.tr X)
  refine ⟨m,?_,?_⟩
  · intro X Y f Z
    apply N.natural_of_generator
    rw [hm,hm]
    exact b.naturality f
  · intro X Y Z
    apply N.crossing_ext
    change (m (X ⊗ Y)).β A = RelativeHalfBraiding.crossProduct ((m X).β A) ((m Y).β A)
    rw [hm,hm,hm,b.tensor d (A).property]

namespace ExactFactorization
variable (h : S.ExactFactorization T)

include h in
/-- Ordered multiplication is a tensor equivalence as soon as the
complementary simples commute with the Fibonacci generator. -/
theorem fibonacci_equivalence_of_commutes
    (comm : ∀ X : T.Category, Simple X → Nonempty (X.obj ⊗ (A).obj ≅ (A).obj ⊗ X.obj)) :
    TensorCategory.IsTensorEquivalent ℂ (FusionProduct ℂ S.Category T.Category) C :=
  (fibonacci_interchange N h.2 comm).some.tensor_equivalence h

include h N in
/-- A commutative Grothendieck ring supplies the required exchange on
objects. No ambient pivotal, braided or ribbon structure is assumed. -/
theorem fibonacci_equivalence
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) :
    TensorCategory.IsTensorEquivalent ℂ (FusionProduct ℂ S.Category T.Category) C := by
  apply h.fibonacci_equivalence_of_commutes N
  intro X hx
  let B := (A).obj
  let Y := X.obj
  let : Simple Y := T.simple_underlying X
  let : Simple B := S.simple_underlying A
  let : Simple (B ⊗ Y) := simple_tensorProduct h.2 (A).property X.property
  let : Simple (Y ⊗ B) := simple_tensorProduct
    (S := T) (T := S) (fun i t s => h.2 i s t) X.property (A).property
  let a := SimpleClass.repOfIso B
  let b := SimpleClass.repOfIso Y
  let c := SimpleClass.repOfIso (Y ⊗ B)
  have p : 0 < fusionMultiplicity ℂ B Y (Y ⊗ B) := by
    rw [← fusionMultiplicity_congr ℂ a b c,comm,fusionMultiplicity_congr ℂ b a c]
    rw [fusionMultiplicity,finrank_endomorphism_simple_eq_one ℂ (Y ⊗ B)]
    exact Nat.one_pos
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp p
  let := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

end ExactFactorization
end CatLib.ClosedSimpleClasses
