/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:59:19 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Separation

/-! # The character criterion for semisimplicity -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

variable (split : IsSplit k C) (P : SimpleProjectiveCovers C)
  (sep : ∀ {T : C} [Projective T] (f : T ⟶ (I.obj (𝟙_ C)).1),
    (∀ i : SimpleClass C, f ▷ i.rep ≫ adjointAction k a i.rep = 0) → f = 0)

include split P sep in
/-- If the actions on simples separate elements, no coordinate can land
nontrivially in the radical of a projective cover. -/
theorem radical_coordinate_zero (T : C) [Projective T] (i : SimpleClass C)
    (v : T ⊗ i.rep ⟶ P.obj i) (hv : v ≫ P.π i = 0) : v = 0 := by
  classical
  let w : ∀ j : SimpleClass C, T ⊗ j.rep ⟶ P.obj j ⊗ 𝟙_ C :=
    Function.update (fun _ => 0) i (v ≫ (ρ_ _).inv)
  let e := actionCoordinates k a P split T
  obtain ⟨f,hf⟩ := e.surjective w
  have h : f = 0 := by
    apply sep
    intro j
    rw [← actionCoordinates_head k a P split, show actionCoordinates k a P split T = e from rfl, hf]
    by_cases hj : j = i
    · subst j
      simp [w,hv]
    · simp [w,hj]
  have hi := congrFun hf i
  rw [h, map_zero, Pi.zero_apply, show w i = _ from Function.update_self ..] at hi
  exact (cancel_mono (ρ_ _).inv).mp (by rw [zero_comp]; exact hi.symm)

include split sep in
theorem semisimple_of_separates : ∀ X : C, IsFiniteSemisimple X := by
  let := RingCategory.simpleUnit (C := C) k
  let i := SimpleClass.of (𝟙_ C)
  let e := SimpleClass.repOfIso (𝟙_ C)
  let Q := SimpleProjectiveCovers.choose k C
  let q := Q.π i
  let := (Q.isCover i).epi
  have mono : Mono q := by
    constructor
    intro Y f g h
    let T := Projective.over Y
    let r := T ◁ e.hom ≫ (ρ_ T).hom ≫ Projective.π Y
    have hr : Epi r := by dsimp [r,T]; infer_instance
    apply (cancel_epi r).mp
    apply sub_eq_zero.mp
    apply radical_coordinate_zero k a split Q sep T i
    rw [Preadditive.sub_comp, assoc r f, assoc r g, h, sub_self]
  let := isIso_of_mono_of_epi q
  apply (projective_unit_iff_semisimple k).mp
  exact Projective.of_iso (asIso q ≪≫ e) (Q.isCover i).projective

/-- Formula (5.16), the twisted Fourier transform associated to a perfect functional. -/
def twistedFourier (l : I.obj (𝟙_ C) ⟶ 𝟙_ (Center C))
    (hl : PerfectEvaluation ((MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)).f ≫ l.f)) :
    (𝟙_ C ⟶ (I.obj (𝟙_ C)).1) ≃ₗ[k] ((I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) :=
  let B := (I.obj (𝟙_ C)).1
  let m := MonObj.mul (X := (TensorFunctor.inducedUnitAlgebra a).X)
  let t : (𝟙_ C ⟶ B) →ₗ[k] (𝟙_ C ⊗ B ⟶ 𝟙_ C) :=
    { toFun f := f ▷ B ≫ m.f ≫ l.f
      map_add' f g := by simp
      map_smul' r f := by simp }
  (LinearEquiv.ofBijective t (hl (𝟙_ C))).trans (Linear.homCongr k (λ_ B) (Iso.refl _))

end

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  (p : PivotalStructure C)

include a in
/-- In the semisimple case the space of class functions has dimension the
number of simple classes. -/
theorem finrank_classFunctions [Fintype (SimpleClass C)]
    (ss : ∀ X : C, IsFiniteSemisimple X) :
    Module.finrank k ((I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) = Fintype.card (SimpleClass C) := by
  let : IsFusionCategory k C := { semisimple := ss }
  let := FusionCategory.ofExisting k C
  let := projective_of_semisimple ss (𝟙_ C)
  obtain ⟨l, hl⟩ := exists_perfect_classFunction k a (FusionCategory.isUnimodular k)
  rw [← (twistedFourier k a l hl).finrank_eq, CentralEnd.finrank_hom_induction k
    (FusionCategory.simpleCovers k) (split_of_isAlgClosed C k) a]
  have eq (j : SimpleClass C) : Module.finrank k
      (𝟙_ C ⊗ j.rep ⟶ (FusionCategory.simpleCovers k).obj j ⊗ 𝟙_ C) = 1 :=
    (Linear.homCongr k (λ_ j.rep) (ρ_ j.rep)).finrank_eq.trans
      (finrank_endomorphism_simple_eq_one k j.rep)
  simp [eq]

/-- Shimizu, Theorem 5.9. In a unimodular pivotal finite tensor category
the character map is bijective precisely in the semisimple case. -/
theorem classFunctionMap_bijective_iff (h : IsUnimodularCategory C) :
    Function.Bijective (classFunctionMap k a p) ↔ ∀ X : C, IsFiniteSemisimple X := by
  have split := split_of_isAlgClosed C k
  constructor
  · intro H
    obtain ⟨l,hl⟩ := exists_perfect_classFunction k a h
    exact semisimple_of_separates k a split fun {_} _ f hf =>
      separates_of_surjective k a p H.2 l.f hl f hf
  · intro ss
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := Fintype.ofFinite (SimpleClass C)
    let b := (GrothendieckRing.compositionBasis (C := C) k).baseChange k
    let := Module.Finite.of_basis b
    have inj := classFunctionMap_injective k a p split
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := classFunctionMap k a p) ((Module.finrank_eq_card_basis b).trans
        (finrank_classFunctions k a ss).symm)).mp inj⟩

open scoped TensorProduct
include p a in
/-- The dimension criterion in Theorem 5.9. -/
theorem character_dimension_iff (h : IsUnimodularCategory C) :
    Module.finrank k (k ⊗[ℤ] GrothendieckRing C) =
      Module.finrank k ((I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) ↔ ∀ X : C, IsFiniteSemisimple X := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let b := (GrothendieckRing.compositionBasis (C := C) k).baseChange k
  let := Module.Finite.of_basis b
  rw [← classFunctionMap_bijective_iff k a p h]
  constructor
  · intro eq
    have inj := classFunctionMap_injective k a p (split_of_isAlgClosed C k)
    exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := classFunctionMap k a p) eq).mp inj⟩
  · exact fun H => (LinearEquiv.ofBijective (classFunctionMap k a p) H).finrank_eq

end CatLib.FusionCenter
