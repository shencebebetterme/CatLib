/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:44:05 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Indicator
public import CatLib.TensorCategory.ExactSequence.FiniteKernel

/-! # Integration detects factorization through projectives -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
  {D : C} (d : IsTensorInvertible D) (v : Normalization k a D)

omit [IsAlgClosed k] in
theorem passage_epi {X Y : C} (f : X ⟶ Y) [Epi f] : Epi (passage k a v.element f) := by
  let q := factorThruImage (contraction k a v.element X)
  have e : q ≫ passage k a v.element f =
      f ▷ (ᘁD : C) ≫ factorThruImage (contraction k a v.element Y) := by
    apply (cancel_mono (inclusion k a v.element Y)).mp
    rw [assoc,passage_inclusion,← assoc,assoc (f ▷ (ᘁD : C))]
    exact (congrArg (· ≫ f) (image.fac _)).trans ((contraction_natural k a v.element f).symm.trans
      (congrArg (f ▷ (ᘁD : C) ≫ ·) (image.fac _).symm))
  have : Epi (f ▷ (ᘁD : C)) := inferInstanceAs (Epi ((tensorRight (ᘁD)).map f))
  exact epi_of_epi_fac e

include d in
theorem integrated_vector :
    ∃ (P : C) (_ : Projective P) (x : 𝟙_ C ⟶ integrated k a v.element P),
      x ≫ inclusion k a v.element P ≠ 0 := by
  by_contra! h
  have z : v.element = 0 := by
    apply (transformEquiv k a D).injective
    rw [transformEquiv_apply, map_zero]
    ext X
    obtain ⟨Q⟩ := EnoughProjectives.presentation X
    let := Q.projective
    let := Q.epi
    have i : inclusion k a v.element Q.p = 0 := by
      apply IsSumOfTensorUnits.ext (integration_trivial k a _ v.invariant d Q.p)
      intro x
      rw [h Q.p inferInstance x,comp_zero]
    apply (cancel_epi Q.f).mp
    change Q.f ≫ (transform k a v.element).app X = _ ≫ 0
    rw [← projection_inclusion, ← assoc, projection_natural, assoc, ← comp_whiskerRight,
      passage_inclusion, i, zero_comp]
    simp
  have hz : 𝟙 (𝟙_ C) = 0 := by rw [← v.normalized, z, zero_comp]
  let := RingCategory.simpleUnit (C := C) k
  exact id_nonzero _ hz

/-- Morphisms that vanish in the stable category. -/
def ThroughProjective {E : Type*} [Category* E] {V W : E} (f : V ⟶ W) : Prop :=
  ∃ (P : E) (_ : Projective P) (i : V ⟶ P) (j : P ⟶ W), i ≫ j = f

include d in
theorem through_iff {X : C} (f : 𝟙_ C ⟶ X) :
    ThroughProjective f ↔ ∃ b, b ≫ inclusion k a v.element X = f := by
  let := RingCategory.simpleUnit (C := C) k
  constructor
  · rintro ⟨P,hP,i,j,rfl⟩
    let := injective_of_projective P
    obtain ⟨Q,_,x,hx⟩ := integrated_vector k a d v
    let m := x ≫ inclusion k a v.element Q
    let : Mono m := mono_of_nonzero_from_simple hx
    let u := Injective.factorThru i m
    refine ⟨x ≫ passage k a v.element (u ≫ j),?_⟩
    rw [assoc, passage_inclusion, ← assoc, ← assoc]
    exact congrArg (· ≫ j) (Injective.comp_factorThru i m)
  · rintro ⟨b,rfl⟩
    obtain ⟨Q⟩ := EnoughProjectives.presentation X
    let := Q.epi
    let q := passage k a v.element Q.f
    let : Epi q := passage_epi k a v Q.f
    let := (integration_trivial k a _ v.invariant d Q.p).split
      (LocallyFinite.finite_length (k := k) _) q
    refine ⟨Q.p,Q.projective,b ≫ section_ q ≫ inclusion k a v.element Q.p,Q.f,?_⟩
    rw [assoc,assoc,← passage_inclusion]
    change b ≫ section_ q ≫ q ≫ _ = _
    rw [IsSplitEpi.id_assoc]

include d in
/-- Theorem 5.5. Rigid transposition identifies the maps through projectives
with the vectors in the integration subobject of W ⊗ V*. -/
theorem projective_iff {V W : C} (f : V ⟶ W) :
    ThroughProjective f ↔ ∃ b, b ≫ inclusion k a v.element (W ⊗ Vᘁ) =
      tensorRightHomEquiv (𝟙_ C) V Vᘁ W ((λ_ V).hom ≫ f) := by
  rw [← through_iff k a d v]
  constructor
  · rintro ⟨P,hP,i,j,rfl⟩
    rw [← assoc, tensorRightHomEquiv_naturality]
    exact ⟨_, projective_tensor_right P (Vᘁ : C), _, _, rfl⟩
  · rintro ⟨P,hP,i,j,e⟩
    refine ⟨_,projective_tensor_right P V, (λ_ V).inv ≫ i ▷ V,
      (tensorRightHomEquiv P V Vᘁ W).symm j,?_⟩
    rw [assoc, ← tensorRightHomEquiv_symm_naturality, e, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]

end CatLib.FusionCenter.Integrals
