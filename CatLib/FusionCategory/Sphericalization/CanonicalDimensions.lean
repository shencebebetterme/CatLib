/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:49:01 +08:00
-/
module

public import CatLib.FusionCategory.Center.SphericalizationDescent
public import CatLib.Modular.NormalizedSymmetry
public import CatLib.FusionCategory.Sphericalization.CanonicalRank

/-! # Dimensions and braiding on canonical sphericalization

The normalized double-dual lift of a simple is simple, and its spherical
dimension squared is the squared norm downstairs. Equivariantization by
the order-two action computes the global dimension. In the braided case
the crossing lifts because the double-dual tensor comparison is braided.
-/

@[expose] public section
noncomputable section
universe u
namespace CatLib.FusionCenter.CanonicalCover
open CategoryTheory MonoidalCategory BraidedCategory SphericalCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] fusion forgetMonoidal CategoricalGroupAction.trivial tensorAction
  coverGroup_card_neZero
variable (k : Type u) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [FusionCategory k C]
local notation "D" => Cover k C
local notation "F" => SphericalCover.forget (canonicalFourthDual (C := C) k)

/-- The intrinsic dimension doubles on the canonical sphericalization. -/
theorem categoricalDimension_twice
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (t : ∀ j : SimpleClass D, j.rep ≅ (doubleDual D).obj j.rep) :
    categoricalDimOfIso k t = 2 * categoricalDimOfIso k s := by
  let e := equivariantizationEquivalence k C
  let : e.functor.Monoidal := equivariantizationMonoidal k C
  let : e.functor.Linear k := equivariantizationLinear k C
  let := SimpleClass.fintype k (Equivariantization k C)
  let b := simpleDoubleDualIso (C := Equivariantization k C) k
  rw [categoricalDimOfIso_equivalence k t b e,
    EquivariantObject.globalCategoricalDim k CoverGroup.{u} C s b,
    show Fintype.card CoverGroup.{u} = 2 by decide, Nat.cast_ofNat]

/-- The global dimension doubles in every characteristic other than two,
even if the original global dimension vanishes (ENO, Proposition 5.14). -/
theorem globalDim_twice :
    TensorCategory.globalDim k D = 2 * TensorCategory.globalDim k C := by
  rw [FusionCategory.intrinsicDim_eq k D (simpleDoubleDualIso k),
    FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k)]
  exact categoricalDimension_twice k _ _

/-- Every simple has a simple spherical lift with the prescribed squared
norm, independently of the comparison used downstairs. -/
theorem exists_simple_dimension (i : SimpleClass C) (t : i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ A : D, Simple A ∧ (F).obj A = i.rep ∧
      squaredNormOfIso k t = pivotalDimension k (pivotal k) A ^ 2 := by
  let := SimpleClass.fintype k C
  obtain ⟨a,ha⟩ := exists_balanced_simple k i.rep
  let A : D := ⟨i.rep, a, (canonicalFourthDual_app k a ha).symm⟩
  let : Simple ((F).obj A) := inferInstanceAs (Simple i.rep)
  let := rigid (C := C) k
  let p := pivotal (C := C) k
  let := (F).simple_of_simple_obj A
  refine ⟨A, inferInstance, rfl, ?_⟩
  have h : squaredNormOfIso k t = squaredNormOfIso k (p.iso.app A) :=
    squaredNormOfIso_map k (X := A) (F) (p.iso.app A) t
  rw [h, squaredNorm_pivotal]
  have e : pivotalDimension k p (Aᘁ : D) = pivotalDimension k p A :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (pivotal_isSpherical k A).symm
  rw [e, sq]

/-- Integrality of squared norms over the original ground field. -/
theorem squaredNorm_integral (i : SimpleClass C) (t : i.rep ≅ (doubleDual C).obj i.rep) :
    IsIntegral ℤ (squaredNormOfIso k t) := by
  let := SimpleClass.fintype k D
  obtain ⟨A, _, _, h⟩ := exists_simple_dimension k i t
  rw [h]
  exact (pivotalDimension_isIntegral k _ A).pow 2

section Braiding
variable [BraidedCategory C]

/-- The ambient crossing intertwines the normalized lifts. -/
def crossing (X Y : D) : X ⊗ Y ≅ Y ⊗ X := by
  refine SphericalCover.isoMk (β_ X.obj Y.obj) ?_
  change (β_ X.obj Y.obj).hom ≫ (Y.lift.1.hom ⊗ₘ X.lift.1.hom) ≫ _ =
    ((X.lift.1.hom ⊗ₘ Y.lift.1.hom) ≫ _) ≫ _
  rw [Category.assoc, BraidedFusionTrace.doubleDualTensor_braiding,
    ← Category.assoc, ← Category.assoc (X.lift.1.hom ⊗ₘ Y.lift.1.hom)]
  exact (braiding_naturality X.lift.1.hom Y.lift.1.hom).symm =≫ _

/-- The canonical sphericalization of a braided fusion category is braided. -/
@[instance_reducible] def braiding : BraidedCategory D := by
  refine BraidedCategory.ofFaithful (F) (crossing k) ?_
  intro X Y
  change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

end Braiding
end CatLib.FusionCenter.CanonicalCover
