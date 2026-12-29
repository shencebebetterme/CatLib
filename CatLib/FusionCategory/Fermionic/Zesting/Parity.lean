/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:19:09 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Forward
public import CatLib.FusionCategory.Fermionic.SuperCenter
public import CatLib.FusionCategory.Grading.MonodromyGrading

/-! # The parity grading detected by an involutive line -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}


/-- Data for an order-two line used to modify the product of two odd
objects. The square of the odd associator scalar is the self-braiding.
Indexing by the predicate on lines keeps the standard choices of scalar
for bosons and fermions separate. -/
class Gluing (L : C → Prop) where
  weight : ℂˣ
  square {f : C} : L f → Nonempty (f ⊗ f ≅ 𝟙_ C)
  ne_unit {f : C} : L f → ¬ Nonempty (f ≅ 𝟙_ C)
  neutral {f : C} : L f → ScalarMonodromy (1 : ℂˣ) f f
  crossing {f : C} : L f → (β_ f f).hom = ((weight : ℂ) * weight) • 𝟙 _

/-- A nontrivial order-two line with identity self-braiding. -/
structure IsBoson (f : C) : Prop where
  square : Nonempty (f ⊗ f ≅ 𝟙_ C)
  ne_unit : ¬ Nonempty (f ≅ 𝟙_ C)
  crossing : (β_ f f).hom = 𝟙 _

instance : Gluing (IsBoson (C := C)) where
  weight := 1
  square h := h.square
  ne_unit h := h.ne_unit
  neutral {f} hf := by
    apply ScalarMonodromy.one_iff.mpr
    change (β_ f f).hom ≫ (β_ f f).hom = _
    simp [hf.crossing]
  crossing h := by simpa using h.crossing

variable {L : C → Prop} [Gluing L]

theorem Gluing.invertible (hf : L f) : IsTensorInvertible f :=
  ⟨f,Gluing.square hf,Gluing.square hf⟩

theorem Gluing.simple (hf : L f) : Simple f := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  exact (Gluing.invertible hf).simple

theorem parity (hf : L f) (X : C) [Simple X] :
    ∃ a : Bool, ScalarMonodromy (sign a) f X := by
  let := FusionCategory.simpleUnit (C := C) ℂ
  let := (Gluing.invertible hf).isEquivalence_tensorLeft
  let : Simple (f ⊗ X) := simple_obj (tensorLeft f) X
  obtain ⟨z,h⟩ := endomorphism_simple_eq_smul_id ℂ (doubleBraiding f X).hom
  have ne : z ≠ 0 := by
    intro e
    exact id_nonzero (f ⊗ X) (by rw [← (doubleBraiding f X).hom_inv_id,← h,e,zero_smul,zero_comp])
  let s := Units.mk0 z ne
  have m : ScalarMonodromy s f X := h.symm
  let g := (Gluing.square hf).some.inv
  let : IsIso (X ◁ g) := inferInstanceAs (IsIso ((tensorLeft X).map g))
  have sqr := ((m.symm.tensor_right m.symm).of_mono_right g).unique
    (Simple.not_isZero X) (ScalarMonodromy.unit_right X)
  have p : z ^ 2 = 1 := (sq z).trans (congrArg Units.val sqr)
  rcases sq_eq_one_iff.mp p with e|e
  · exact ⟨false,show ScalarMonodromy 1 f X from (show s = 1 from Units.ext e) ▸ m⟩
  exact ⟨true,show ScalarMonodromy (-1 : ℂˣ) f X from (show s = -1 from Units.ext e) ▸ m⟩

theorem exists_odd (hf : L f) (nd : IsMugerNondegenerate C) :
    ∃ i : SimpleClass C, ScalarMonodromy (-1 : ℂˣ) f i.rep := by
  let := Gluing.simple hf
  by_contra! h
  have all (i : SimpleClass C) : Centralizes f i.rep := by
    obtain ⟨a,p⟩ := parity hf i.rep
    cases a
    · exact ScalarMonodromy.one_iff.mp p
    exact (h i p).elim
  have e := (isMugerNondegenerate_iff ℂ).mp nd (SimpleClass.of f) (fun j =>
    ((all j).symm.of_mono_right (SimpleClass.repOfIso f).hom).symm)
  exact Gluing.ne_unit hf ⟨(SimpleClass.repOfIso f).symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫
    fusionUnitClassRepIso ℂ⟩

end CatLib.Fermionic.Zest
