/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:57:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.BlockDimension
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-! # Scalar squared norms in multifusion blocks

In a block with endpoints `U,V` the two closed loops act on different simple
summands of the tensor unit. We take the scalar on each summand separately.
Both loops are nonzero by the triangle identities and the multiplicity-one
property for the corresponding summand of a tensor product with a dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [MultifusionCategory k C]
    {U V X Y : C} [Simple U] [Simple V]
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- Extract the scalar by which a unit endomorphism acts on the summand `U`. -/
def unitComponent (s : End (𝟙_ C)) : k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End U)) (split_of_isAlgClosed C k U)).symm
    (End.of (u.i ≫ s.asHom ≫ u.r))

/-- The scalar squared norm of an object, using the two opposite pairings. -/
def blockPairingNorm (a : ExactPairing X Y) (b : ExactPairing Y X) : k :=
  unitComponent k u (End.of (a.coevaluation' ≫ b.evaluation')) *
    unitComponent k v (End.of (b.coevaluation' ≫ a.evaluation'))

private theorem unitComponent_ne_zero {s : End (𝟙_ C)} (h : u.i ≫ s.asHom ≫ u.r ≠ 0) :
    unitComponent k u s ≠ 0 := by
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End U)) (split_of_isAlgClosed C k U)
  intro hz
  apply h
  exact congrArg End.asHom ((e.symm.map_eq_zero_iff).mp hz)

variable [Simple X] (a : ExactPairing X Y) (b : ExactPairing Y X)

omit [IsAlgClosed k] in
include k in
private theorem whiskered_maps_ne_zero :
    a.coevaluation' ▷ X ≠ 0 ∧ X ◁ a.evaluation' ≠ 0 ∧
      X ◁ b.coevaluation' ≠ 0 ∧ b.evaluation' ▷ X ≠ 0 := by
  have left (h : (λ_ X).hom ≫ (ρ_ X).inv = 0) : False :=
    id_nonzero X (by simpa using congrArg (fun f => (λ_ X).inv ≫ f ≫ (ρ_ X).hom) h)
  have right (h : (ρ_ X).hom ≫ (λ_ X).inv = 0) : False :=
    id_nonzero X (by simpa using congrArg (fun f => (ρ_ X).inv ≫ f ≫ (λ_ X).hom) h)
  refine ⟨fun h => left ?_, fun h => left ?_, fun h => right ?_, fun h => right ?_⟩
  all_goals first | simpa [h] using a.evaluation_coevaluation'.symm
                  | simpa [h] using b.coevaluation_evaluation'.symm

/-- Each simple in `Cᵢⱼ` has nonzero scalar squared norm, including when
the summands `i` and `j` differ. This part holds in every characteristic. -/
theorem blockPairingNorm_ne_zero (hx : block u v X) : blockPairingNorm k u v a b ≠ 0 := by
  let : IsIso (u.i ▷ X) := hx.1
  let : IsIso (X ◁ v.i) := hx.2
  have ur : u.r ▷ X = inv (u.i ▷ X) := by
    apply (cancel_epi (u.i ▷ X)).mp
    rw [← comp_whiskerRight, u.retract, id_whiskerRight, IsIso.hom_inv_id]
  have vr : X ◁ v.r = inv (X ◁ v.i) := by
    apply (cancel_epi (X ◁ v.i)).mp
    rw [← whiskerLeft_comp, v.retract, whiskerLeft_id, IsIso.hom_inv_id]
  let := a
  let := b
  let E := (Linear.homCongr k (asIso (u.i ▷ X) ≪≫ λ_ X).symm (Iso.refl X)) ≪≫ₗ
    tensorRightHomLinearEquiv k U X Y X
  let D := (Linear.homCongr k (asIso (X ◁ v.i) ≪≫ ρ_ X).symm (Iso.refl X)) ≪≫ₗ
    tensorLeftHomLinearEquiv k V Y X X
  obtain ⟨ca,ea,cb,eb⟩ := whiskered_maps_ne_zero k a b
  have i₁ : u.i ≫ a.coevaluation' ≠ 0 := by
    intro h
    apply ca
    apply (cancel_epi (u.i ▷ X)).mp
    rw [← comp_whiskerRight, h]
    simp
  have p₁ : b.evaluation' ≫ u.r ≠ 0 := by
    intro h
    apply eb
    apply (cancel_mono (inv (u.i ▷ X))).mp
    rw [← ur, ← comp_whiskerRight, h]
    simp
  have i₂ : v.i ≫ b.coevaluation' ≠ 0 := by
    intro h
    apply cb
    apply (cancel_epi (X ◁ v.i)).mp
    rw [← whiskerLeft_comp, h]
    simp
  have p₂ : a.evaluation' ≫ v.r ≠ 0 := by
    intro h
    apply ea
    apply (cancel_mono (inv (X ◁ v.i))).mp
    rw [← vr, ← whiskerLeft_comp, h]
    simp
  let := epi_of_nonzero_to_simple p₁
  let := epi_of_nonzero_to_simple p₂
  apply mul_ne_zero <;> apply unitComponent_ne_zero
  · simpa only [Category.assoc] using nonzero_comp_of_multiplicity_one k
      (IsMultifusionCategory.semisimple (k := k) _) (E.finrank_eq.symm.trans
        (finrank_endomorphism_simple_eq_one k X)) i₁ (b.evaluation' ≫ u.r)
  · simpa only [Category.assoc] using nonzero_comp_of_multiplicity_one k
      (IsMultifusionCategory.semisimple (k := k) _) (D.finrank_eq.symm.trans
        (finrank_endomorphism_simple_eq_one k X)) i₂ (a.evaluation' ≫ v.r)

/-- Formula (7.70), with the scalar of each closure taken at the
corresponding endpoint of the block. -/
def blockNormOfIso (s : X ≅ (doubleDual C).obj X) : k :=
  blockPairingNorm k u v (HasRightDual.exact (X := X)) (FusionCenter.reversePairing s)

/-- Changing the double-dual comparison on a simple does not change its norm. -/
theorem blockNormOfIso_independent (s t : X ≅ (doubleDual C).obj X) :
    blockNormOfIso k u v s = blockNormOfIso k u v t := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s.hom ≫ t.inv)
  have ht : c • t.hom = s.hom := by simpa [Linear.smul_comp] using hc =≫ t.hom
  have hn : c ≠ 0 := by
    intro h
    exact id_nonzero X (by rw [← s.hom_inv_id, ← ht, h, zero_smul, zero_comp])
  have hi : c⁻¹ • t.inv = s.inv := by
    apply (cancel_epi s.hom).mp
    rw [Iso.hom_inv_id, ← ht, Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id,
      smul_smul, mul_inv_cancel₀ hn, one_smul]
  have compScalar {A : C} [Simple A] (r : Retract A (𝟙_ C)) (f : 𝟙_ C ⟶ 𝟙_ C) (c : k) :
      unitComponent k r (End.of (c • f)) = c * unitComponent k r (End.of f) := by
    unfold unitComponent
    dsimp only
    rw [Linear.smul_comp, Linear.comp_smul]
    let e := AlgEquiv.ofBijective (Algebra.ofId k (End A)) (split_of_isAlgClosed C k A)
    exact e.symm.toLinearEquiv.map_smul c (End.of (r.i ≫ f ≫ r.r))
  unfold blockNormOfIso blockPairingNorm
  change unitComponent k u (End.of (η_ X (Xᘁ : C) ≫ s.hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C))) *
    unitComponent k v (End.of ((η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ s.inv) ≫ ε_ X (Xᘁ : C))) = _
  rw [← ht, ← hi, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, compScalar, compScalar]
  unfold FusionCenter.reversePairing
  simp only [mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]
  rfl

/-- The scalar squared norm of a simple class in a specified block. -/
def blockNorm (i : SimpleClass C) : k :=
  blockNormOfIso k u v (semisimple_iso_doubleDual k
    (IsMultifusionCategory.semisimple (k := k)) i.rep).some

/-- Nonvanishing of every simple scalar squared norm. -/
theorem blockNorm_ne_zero {i : SimpleClass C} (hi : block u v i.rep) : blockNorm k u v i ≠ 0 :=
  blockPairingNorm_ne_zero k u v _ _ hi

/-- The categorical dimension of the component, a sum over its simple labels. -/
def blockDimension : k := by
  classical
  let := SimpleClass.fintype k C
  exact ∑ i : SimpleClass C, if block u v i.rep then blockNorm k u v i else 0

/-- A block containing only one simple class has nonzero dimension, even
in positive characteristic. This also applies to off-diagonal blocks. -/
theorem blockDimension_ne_zero_of_unique (i : SimpleClass C) (hi : block u v i.rep)
    (unique : ∀ j : SimpleClass C, block u v j.rep → j = i) :
    blockDimension k u v ≠ 0 := by
  classical
  let := SimpleClass.fintype k C
  unfold blockDimension
  rw [Finset.sum_eq_single i]
  · simpa [hi] using blockNorm_ne_zero k u v hi
  · intro j _ hj
    simp [show ¬ block u v j.rep from fun h => hj (unique j h)]
  · simp

end CatLib.BlockMorita
