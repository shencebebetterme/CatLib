/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:10:01 +08:00
-/
module

public import CatLib.TensorCategory.DominantEquivalence
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.TensorStructure

/-! # Detecting the inverse of the distinguished object (EGNO 6.4.1)

The calculation on projective covers on p. 126 applies to all projectives.
Taking X = D in it computes every composition multiplicity of D ⊗ Dᘁ
directly. Consequently this object has the same class as the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits GrothendieckRing

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C]

/-- An epimorphism of objects of equal FP dimension is an isomorphism. -/
theorem FiniteTensorCategory.isIso_of_epi_of_fpDim_eq {X Y : C} (f : X ⟶ Y) [Epi f]
    (eq : fpDim k X = fpDim k Y) : IsIso f := by
  have seq : (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have h := fpDim_shortExact k _ seq
  change fpDim k X = fpDim k (kernel f) + fpDim k Y at h
  have hz := (fpDim_eq_zero_iff k (kernel f)).mp (add_eq_right.mp (h.symm.trans eq))
  have := Preadditive.mono_of_isZero_kernel f hz
  exact isIso_of_mono_of_epi f

namespace IsDistinguishedObject
variable {D : C} (h : ∀ (T : C) [Projective T],
    Module.finrank k (T ⟶ D) = Module.finrank k (𝟙_ C ⟶ T))

include h

omit [IsAlgClosed k] in
/-- The projective Hom formula behind the permutation of p. 126. -/
theorem dual_rank_of_projective_ranks (P X : C) [Projective P] :
    Module.finrank k ((Pᘁ : C) ⟶ X) = Module.finrank k (P ⟶ D ⊗ (Xᘁ : C)) := by
  have := projective_tensor_right P X
  calc
    _ = Module.finrank k (𝟙_ C ⟶ P ⊗ X) :=
      ((Linear.homCongr k (ρ_ (Pᘁ : C)).symm (Iso.refl X)).trans
        (tensorLeftHomLinearEquiv k (𝟙_ C) P (Pᘁ : C) X)).finrank_eq
    _ = Module.finrank k (P ⊗ X ⟶ D) := (h _).symm
    _ = _ := (tensorRightHomLinearEquiv k P X (Xᘁ : C) D).finrank_eq

omit [IsAlgClosed k] in
/-- On every projective, maps into D ⊗ Dᘁ and into the unit have equal dimension. -/
theorem unit_rank_of_projective_ranks (P : C) [Projective P] :
    Module.finrank k (P ⟶ D ⊗ (Dᘁ : C)) = Module.finrank k (P ⟶ 𝟙_ C) := by
  have := projective_dual P
  rw [← dual_rank_of_projective_ranks k h, h]
  exact ((Linear.homCongr k (Iso.refl (𝟙_ C)) (λ_ (Pᘁ : C)).symm).trans
    ((tensorRightHomLinearEquiv k (𝟙_ C) P (Pᘁ : C) (𝟙_ C)).symm.trans
      (Linear.homCongr k (λ_ P) (Iso.refl (𝟙_ C))))).finrank_eq

/-- The projective multiplicity formula gives the unit class, including
all possible nonsplit extensions. -/
theorem tensor_dual_class_of_projective_ranks : of (D ⊗ (Dᘁ : C)) = of (𝟙_ C) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  apply (coordinates k).injective
  ext i
  rw [P.coordinates_eq_multiplicity k, P.coordinates_eq_multiplicity k]
  exact congrArg Nat.cast (unit_rank_of_projective_ranks k h (P.obj i))

omit [IsAlgClosed k] in
/-- The unit map is a monomorphism. Equality of dimensions on the
projective presentation of its target makes it an epimorphism. -/
theorem coevaluation_iso_of_projective_ranks (s : Simple D) :
    IsIso (η_ D (Dᘁ : C)) := by
  have := RingCategory.simpleUnit (C := C) k
  have m := (coevaluation_mono_evaluation_epi D (Dᘁ : C) (id_nonzero _)).1
  let P := Projective.over (D ⊗ (Dᘁ : C))
  let f := Linear.rightComp k P (η_ D (Dᘁ : C))
  have inj : Function.Injective f := fun _ _ e => (cancel_mono _).mp e
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (unit_rank_of_projective_ranks k h P).symm).mp inj
  obtain ⟨g, e⟩ := surj (Projective.π _)
  have ep : Epi (η_ D (Dᘁ : C)) := epi_of_epi_fac (f := g) e
  exact isIso_of_mono_of_epi _

omit [IsAlgClosed k] in
/-- Over any field, the triangle identity and the epimorphic evaluation
now imply that evaluation is an isomorphism too. -/
theorem invertible_of_projective_ranks (s : Simple D) : IsTensorInvertible D := by
  have := RingCategory.simpleUnit (C := C) k
  let V := (Dᘁ : C)
  have he := (coevaluation_mono_evaluation_epi D V (id_nonzero _)).2
  have : IsIso (η_ D V) := coevaluation_iso_of_projective_ranks k h s
  have : IsIso (η_ D V ▷ D ≫ (α_ D V D).hom ≫ D ◁ ε_ D V) := by
    rw [ExactPairing.evaluation_coevaluation]
    infer_instance
  have := IsIso.of_isIso_comp_left (η_ D V ▷ D) ((α_ D V D).hom ≫ D ◁ ε_ D V)
  have := IsIso.of_isIso_comp_left (α_ D V D).hom (D ◁ ε_ D V)
  have : Mono (ε_ D V) := by
    refine ⟨fun {Z} f g e => ?_⟩
    have le : D ◁ f = D ◁ g := by
      apply (cancel_mono (D ◁ ε_ D V)).mp
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, e]
    have ve : (V ⊗ D) ◁ f = (V ⊗ D) ◁ g := by
      apply (cancel_mono (α_ V D (V ⊗ D)).hom).mp
      rw [associator_naturality_right, associator_naturality_right, le]
    have ue : 𝟙_ C ◁ f = 𝟙_ C ◁ g := by
      let := (tensorRightAdjunction Z (Zᘁ : C)).isLeftAdjoint
      have : Epi (ε_ D V ▷ Z) := (tensorRight Z).map_epi (ε_ D V)
      apply (cancel_epi (ε_ D V ▷ Z)).mp
      rw [← whisker_exchange, ← whisker_exchange, ve]
    apply (cancel_epi (λ_ Z).hom).mp
    rw [← leftUnitor_naturality, ← leftUnitor_naturality, ue]
  have := isIso_of_mono_of_epi (ε_ D V)
  exact isTensorInvertible_of_pairing D V

end IsDistinguishedObject
end CatLib
