/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:48:01 +08:00
-/
module

public import CatLib.ModularFunctor.ExchangeVacuum
public import CatLib.ModularFunctor.TorusMaslov

/-! # The torus action from the punctured exchange and meridian

With the coend cut, the distinguished vectors are the pivotal cups.
These give a basis, in which the two geometric operations have the
oriented Hopf matrix and the diagonal twist matrix respectively.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory Limits FusionCenter Matrix
open scoped Classical MatrixGroups
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)

local notation "L" => SimpleClass C
local notation "P" => (fun i : SimpleClass C => ((SimpleClass.rep i)ᘁ : C) ⊗ SimpleClass.rep i)
local notation "H" => handleObject (C := C) k
local notation "V" => 𝟙_ C ⟶ handleObject (C := C) k
local notation "p" => r.toBraidingTwist.toPivotal
local notation "E" => Fintype.equivFin L

/-- The pivotal cup spans the vacuum outgoing leg. -/
def seamLine (i : L) : k ≃ₗ[k] (𝟙_ C ⟶ P i) := by
  letI := p
  letI := ChosenPivotal.leftDualPairing i.rep
  let scalars : k ≃ₗ[k] (i.rep ⟶ i.rep) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 i.rep))
      ⟨smul_left_injective k (id_nonzero i.rep), endomorphism_simple_eq_smul_id k⟩
  exact scalars ≪≫ₗ Linear.homCongr k (ρ_ i.rep).symm (Iso.refl _) ≪≫ₗ
    tensorLeftHomLinearEquiv k (𝟙_ C) (i.repᘁ : C) i.rep i.rep

omit [Fintype L] in
theorem seamLine_one (i : L) :
    seamLine k r i 1 = bidualCup (X := i.rep) ((p).iso.app i.rep) := by
  let := p
  let := ChosenPivotal.leftDualPairing i.rep
  change _ = η_ (i.repᘁ : C) i.rep
  simp [seamLine, Linear.homCongr, tensorLeftHomLinearEquiv, tensorLeftHomEquiv]
  monoidal

def closedCoordinates : (V) ≃ₗ[k] (L → k) :=
  seamCoordinates k (𝟙_ C) ≪≫ₗ LinearEquiv.piCongrRight fun i => (seamLine k r i).symm

local notation "e" => closedCoordinates k r

theorem closedCoordinates_cup (i : L) :
    e (bidualCup (X := i.rep) ((p).iso.app i.rep) ≫ handleLeg k i.rep) = Pi.single i 1 := by
  funext j
  change (seamLine k r j).symm
    (((𝟙 _ ≫ _) ≫ (seamIso k).hom) ≫ biproduct.π (P) j) = _
  rw [Category.id_comp, handleLeg, seamLeg_simple]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  by_cases h : i = j
  · subst j
    rw [biproduct.ι_π_self, Category.comp_id, ← seamLine_one k r i]
    simp
  · simp [h, Ne.symm h]

theorem handleLeg_meridian (i : L) :
    handleLeg k i.rep ≫ (handleMeridian k r).asIso.hom = twistScalar k r i • handleLeg k i.rep := by
  have h : biproduct.ι (handleSummand k) (E i) ≫ (handleMeridian k r).asIso.hom =
      twistScalar k r i • biproduct.ι (handleSummand k) (E i) := by
    apply biproduct.hom_ext
    intro j
    rw [Category.assoc, handleMeridian_channel, Linear.comp_smul, Linear.smul_comp]
    by_cases he : E i = j
    · subst j
      rw [Equiv.symm_apply_apply]
    · simp [he]
  simp only [handleLeg, seamLeg_simple, seamIso, biproduct.whiskerEquiv, biproduct.ι_desc,
    Category.assoc, Equiv.symm_symm, h, Linear.comp_smul]

local notation "T" => onBlock k (𝟙_ C) H (handleMeridian k r)
local notation "U" => diagonal (twistScalar k r)

theorem closedCoordinates_meridian (x : V) : e (T x) = U *ᵥ e x := by
  have h : LinearMap.toMatrix' ((e).toLinearMap ∘ₗ (T).toLinearMap ∘ₗ (e).symm.toLinearMap) =
      U := by
    ext i j
    rw [LinearMap.toMatrix'_apply, ← closedCoordinates_cup k r j]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change e ((_ ≫ handleLeg k j.rep) ≫ (handleMeridian k r).asIso.hom) i = _
    rw [Category.assoc, handleLeg_meridian, Linear.comp_smul, map_smul, closedCoordinates_cup]
    simp [diagonal_apply, Pi.single_apply, mul_ite]
    split <;> simp_all
  rw [← h, LinearMap.toMatrix'_mulVec]
  simp

variable (hm : r.IsModular k) (δ : kˣ)
local notation "S" => puncturedExchange k r hm δ (𝟙_ C)
local notation "B" => ((δ : k)⁻¹ • hopfLinkMatrix k r)

/-- The matrix of the exchange on the entire closed block. -/
theorem closedCoordinates_exchange (x : V) : e (S x) = B *ᵥ e x := by
  have h : LinearMap.toMatrix' ((e).toLinearMap ∘ₗ (S).toLinearMap ∘ₗ (e).symm.toLinearMap) =
      B := by
    ext i j
    rw [LinearMap.toMatrix'_apply, ← closedCoordinates_cup k r j]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (seamLine k r i).symm (seamCoordinates k (𝟙_ C) (S _) i) = _
    rw [puncturedExchange_vacuum k r hm δ j i, map_smul, ← seamLine_one k r i,
      LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one, r.sMatrix_comm k j,
      div_eq_mul_inv, mul_comm]
    rfl
  rw [← h, LinearMap.toMatrix'_mulVec]
  simp


variable (hδ : (δ : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)
include hδ

/-- Changing from pivotal cups to coevaluations identifies the oriented
exchange with the inverse of the ordinary normalized S-move. -/
theorem closedExchange_inverse (x : V) :
    handleExchange k r hm hδ ((vacuumTorusCoordinates k).symm (e (S x))) =
      (vacuumTorusCoordinates k).symm (e x) := by
  apply (vacuumTorusCoordinates k).injective
  rw [vacuumTorusCoordinates_exchange, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, closedCoordinates_exchange, mulVec_mulVec,
    smul_mul_assoc, mul_smul_comm, sMatrix_mul_hopfLink k r hm,
    smul_smul, smul_smul, ← hδ, ← sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 δ.ne_zero),
    one_smul, one_mulVec]

/-- The fourth power and cubic relations on the space of closed states.
The scalar anomaly uses the positive Gauss sum for this orientation. -/
theorem closedExchange_relations :
    (∀ x : V, (S ^ 4) x = x) ∧
    (∀ x : V, ((S * T) ^ 3) x = (positiveGaussSum k r / (δ : k)) • (S ^ 2) x) := by
  obtain ⟨-, four, cube⟩ := normalized_hopfLink_relations k r hm hδ
  have hp (s : (V) ≃ₗ[k] (V)) (m : Matrix L L k) (h : ∀ x, e (s x) = m *ᵥ e x)
      (x : V) (n : ℕ) : e ((s ^ n) x) = (m ^ n) *ᵥ e x := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change e (s ((s ^ n) x)) = _
      rw [h, ih, mulVec_mulVec]
  have hs := hp (S) (B) (closedCoordinates_exchange k r hm δ)
  have ht := hp (S * T) (B * U) (fun x => by
    change e (S (T x)) = _
    rw [closedCoordinates_exchange, closedCoordinates_meridian, mulVec_mulVec])
  constructor <;> intro x <;> apply (e).injective
  · rw [hs, four, one_mulVec]
  · rw [ht, cube, smul_mulVec, map_smul, hs]

/-- The two operators obtained from the coend pairing and the ribbon
twist determine the projective action of the torus modular group. -/
theorem closedExchange_representation :
    ∃! ρ : SL(2,ℤ) →* ((V) ≃ₗ[k] (V)) ⧸ Subgroup.center _,
      ρ ModularGroup.S = QuotientGroup.mk' _ (S) ∧
      ρ ModularGroup.T = QuotientGroup.mk' _ (T) := by
  obtain ⟨four, cube⟩ := closedExchange_relations k r hm δ hδ
  exact projective_torus (S) (T) (1 : k) _ (fun x => by rw [four, one_smul]) cube

/-- Integer weights remove the projective ambiguity. The generator of
the kernel acts by the normalized positive Gauss sum. Here the meridian
is horizontal and the product of `ST` with itself adds weight one. -/
theorem closedExchange_weighted :
    ∃ ρ : TorusMaslov.Weighted →* ((V) ≃ₗ[k] (V)),
      ρ ⟨ModularGroup.S, 1⟩ = S ∧ ρ ⟨ModularGroup.T, 1⟩ = T ∧
      ∀ n : ℤ, ρ (TorusMaslov.extension.inl (.ofAdd n)) =
        (LinearEquiv.smulOfUnit (M := V) (surgeryAnomaly k r hm δ)) ^ n := by
  let a := surgeryAnomaly k r hm δ
  let z : Subgroup.center ((V) ≃ₗ[k] (V)) := ⟨LinearEquiv.smulOfUnit a, by
    apply Subgroup.mem_center_iff.mpr
    intro f
    apply LinearEquiv.ext
    intro x
    exact map_smul f (a : k) x⟩
  obtain ⟨four, cube⟩ := closedExchange_relations k r hm δ hδ
  apply TorusMaslov.exists_action (z := z)
  · exact LinearEquiv.ext four
  · rw [Subgroup.mem_center_iff.mp z.property]
    exact LinearEquiv.ext cube

end CatLib.ModularFunctor
