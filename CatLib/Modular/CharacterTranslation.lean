/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:53:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CharacterTwist
public import CatLib.Modular.VerlindeOver
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension
public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # Translation by a lifted character on simple labels

Tensor product with the lifted character permutes labels. The balancing
equation gives the twist of the translate. The fusion character identity
then computes the corresponding row of the Hopf-link matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [CommGroup G]
  (γ : FusionGrading k C G) (nd : IsMugerNondegenerate C) (χ : G →* kˣ)
local notation "J" => characterObject γ nd χ
local notation "L" => SimpleClass C

/-- Left translation by the character object on simple classes. -/
def characterTranslate : Equiv.Perm L :=
  let := (γ.characterObject_invertible nd χ).isEquivalence_tensorLeft
  SimpleClass.equivOfEquivalence (tensorLeft J).asEquivalence

local notation "P" => characterTranslate γ nd χ

def characterTranslateIso (i : L) : (P i).rep ≅ J ⊗ i.rep :=
  let := (γ.characterObject_invertible nd χ).isEquivalence_tensorLeft
  SimpleClass.mapRepIso (tensorLeft J) i

variable (r : RibbonStructure C) {c : G}
  (ht : ∀ ψ : G →* kˣ, r.θ.hom.app (γ.characterObject nd ψ) =
    (ψ c : k) • 𝟙 (γ.characterObject nd ψ))

omit [Fintype (SimpleClass C)] [CharZero k] in
/-- An invertible has squared ribbon dimension one even for a nonpositive ribbon. -/
theorem _root_.CatLib.FusionCenter.ribbonDimension_sq_of_invertible
    {X : C} (hx : IsTensorInvertible X) :
    pivotalDimension k r.toBraidingTwist.toPivotal X ^ 2 = 1 := by
  let p := r.toBraidingTwist.toPivotal
  let := (hx.pairing_isIso (Xᘁ)).2
  have hd : pivotalDimension k p X = pivotalDimension k p (Xᘁ) :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (r.isSpherical X)
  have he : pivotalDimension k p (X ⊗ Xᘁ) = pivotalDimension k p (𝟙_ C) :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p (asIso (η_ X (Xᘁ))).symm)
  rw [pivotalDimension_tensor, ← hd, pivotalDimension_unit_over, ← sq] at he
  exact he

/-- Left translation preserves squared dimensions. -/
theorem characterTranslate_dimension_sq (i : L) :
    ribbonSimpleDimensionOver k r (P i) ^ 2 = ribbonSimpleDimensionOver k r i ^ 2 := by
  let p := r.toBraidingTwist.toPivotal
  have he : ribbonSimpleDimensionOver k r (P i) = pivotalDimension k p (J ⊗ i.rep) :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (pivotalDimension_iso p (γ.characterTranslateIso nd χ i))
  rw [he, pivotalDimension_tensor, mul_pow,
    ribbonDimension_sq_of_invertible r (γ.characterObject_invertible nd χ), one_mul]

include ht

theorem characterTranslate_degree [Finite G] (i : L) : γ.degree (P i) = γ.degree i := by
  apply (γ.component_simple_rep _ _).mp
  apply (γ.component k C _).prop_of_iso (γ.characterTranslateIso nd χ i).symm
  simpa only [one_mul] using γ.tensor_support (γ.characterObject_neutral nd r ht χ)
    ((γ.component_simple_rep _ i).mpr rfl)

theorem characterTranslate_twist (i : L) :
    twistScalar k r (P i) = (χ c : k) * (χ (γ.degree i) : k) * twistScalar k r i := by
  apply twistScalar_of_iso r _ (γ.characterTranslateIso nd χ i)
  rw [r.tensor, ht χ, ← twistScalar_smul_id k r i,
    γ.characterLift_braiding nd χ ((γ.component_simple_rep _ i).mpr rfl)]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    whiskerLeft_id, id_whiskerRight, Category.comp_id, smul_smul]
  ring_nf

/-- Transformation rule for Hopf entries when the simple dimensions are all one. -/
theorem characterTranslate_sMatrix
    (hd : ∀ i, ribbonSimpleDimensionOver k r i = 1) (i j : L) :
    r.sMatrix k (P i) j = (χ (γ.degree j) : k) * r.sMatrix k i j := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (γ.characterObject_invertible nd χ).simple
  let u : L := SimpleClass.of J
  have mult (a b : L) : fusionMultiplicity k u.rep a.rep b.rep = if b = P a then 1 else 0 := by
    let e : u.rep ⊗ a.rep ≅ (P a).rep :=
      (SimpleClass.repOfIso J ⊗ᵢ Iso.refl a.rep) ≪≫ (γ.characterTranslateIso nd χ a).symm
    rw [fusionMultiplicity, (Linear.homCongr k (Iso.refl b.rep) e).finrank_eq,
      finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep, SimpleClass.of_rep]
  have row : r.sMatrix k u j = (χ (γ.degree j) : k) := by
    apply mul_left_cancel₀ (mul_ne_zero (Vafa.twistUnit k r u).ne_zero (Vafa.twistUnit k r j).ne_zero)
    change twistScalar k r u * twistScalar k r j * _ = twistScalar k r u * twistScalar k r j * _
    rw [sMatrix_balancing_sum_over, twistScalar_of_iso r u (SimpleClass.repOfIso J) (ht χ)]
    simp only [mult, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ribbonTrace_id_eq_ribbonSimpleDimensionOver,
      hd, mul_one, γ.characterTranslate_twist nd χ r ht]
    ring
  have p := sMatrix_product_factored_over k r j u i
  rw [r.sMatrix_comm k j u, row, r.sMatrix_comm k j i, hd, one_mul] at p
  simpa only [mult, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, r.sMatrix_comm k j (P i)] using p.symm

end CatLib.FusionGrading
