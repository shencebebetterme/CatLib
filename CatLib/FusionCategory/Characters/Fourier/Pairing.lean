/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:54:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.Contraction
public import CatLib.FusionCategory.Characters.Semisimplicity
public import CatLib.FusionCategory.Integrals.ModularLaws

/-! # The integral obtained by contracting the Frobenius copairing -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category Contraction
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (h : IsUnimodularCategory C) (l : I.obj (𝟙_ C) ⟶ 𝟙_ (Center C)) (nz : l ≠ 0)
local notation "U" => I.obj (𝟙_ C)
local notation "A" => Sigma.fst (U)
local notation "M" => MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "u₀" => MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

include h nz in
theorem central_perfect : PerfectEvaluation ((M) ≫ l) := by
  have hm := inducedUnit_mul_counit a
  rw [unitors_equal] at hm
  exact perfect_induced a (M) hm l (representable k a h l nz)

/-- The exact pairing is constructed inside the center. -/
@[instance_reducible] def frobeniusPairing : ExactPairing (U) (U) :=
  (central_perfect k a h l nz).pairing.choose

theorem evaluation_eq : (frobeniusPairing k a h l nz).evaluation' = (M) ≫ l :=
  (central_perfect k a h l nz).pairing.choose_spec

@[instance_reducible] def underlyingPairing : ExactPairing (A) (A) :=
  let := frobeniusPairing k a h l nz
  mapExactPairing (Center.forget C) (U) (U)

theorem cap_eq : (underlyingPairing k a h l nz).evaluation' = (M).f ≫ l.f := by
  change 𝟙 _ ≫ (frobeniusPairing k a h l nz).evaluation'.f ≫ 𝟙 _ = _
  rw [evaluation_eq,id_comp,comp_id]
  rfl

theorem cup_eq : (underlyingPairing k a h l nz).coevaluation' =
    (frobeniusPairing k a h l nz).coevaluation'.f := by
  change 𝟙 _ ≫ (frobeniusPairing k a h l nz).coevaluation'.f ≫ 𝟙 _ = _
  rw [id_comp,comp_id]

include h nz in
theorem perfect : PerfectEvaluation ((M).f ≫ l.f) := by
  rw [← cap_eq k a h l nz]
  exact perfectEvaluation _

/-- Equation (5.17) for the twisted Fourier transform. -/
theorem twisted_inverse (f : (A) ⟶ 𝟙_ C) :
    (twistedFourier k a l (perfect k a h l nz)).symm f = first (underlyingPairing k a h l nz) f := by
  apply (twistedFourier k a l (perfect k a h l nz)).injective
  rw [LinearEquiv.apply_symm_apply]
  let p := underlyingPairing k a h l nz
  change f = ((λ_ (A)).inv ≫ first p f ▷ (A) ≫ (M).f ≫ l.f) ≫ 𝟙 _
  rw [comp_id,← cap_eq k a h l nz,first_eval,Iso.inv_hom_id_assoc]

def canonicalIntegral : 𝟙_ C ⟶ (A) := second (underlyingPairing k a h l nz) (ε₀)

omit [IsAlgClosed k] in
theorem unit_left : leftAction a (𝟙_ C) = (M).f := by
  have t := left_map a (𝟙 (𝟙_ C))
  rw [I.map_id,Center.id_f,comp_id,whiskerLeft_id,id_comp] at t
  exact t

omit [IsAlgClosed k] in
theorem unit_right : rightAction a (𝟙_ C) = (M).f := by
  have t := right_map a (𝟙 (𝟙_ C))
  rw [I.map_id,Center.id_f,comp_id,id_whiskerRight,id_comp] at t
  exact t

/-- Proposition 5.5. Contracting the second factor against the counit recovers
the unique integral which pairs to one against the specified cointegral. -/
theorem canonical_spec :
    LeftInvariant (M).f (ε₀) (canonicalIntegral k a h l nz) ∧
    canonicalIntegral k a h l nz ≫ l.f = 𝟙 _ := by
  obtain ⟨t,⟨ht,e⟩,_⟩ := left_integrals k a h l nz (𝟙 (𝟙_ C))
  rw [unit_left k a] at ht
  suffices w : canonicalIntegral k a h l nz = t by rwa [w,and_iff_right ht]
  let p := underlyingPairing k a h l nz
  apply (perfect_left p (𝟙_ C)).injective
  change (A) ◁ second p (ε₀) ≫ p.evaluation' = (A) ◁ t ≫ p.evaluation'
  rw [second_eval,cap_eq,← assoc]
  unfold LeftInvariant at ht
  erw [ht,assoc,assoc,e,comp_id]
  monoidal

theorem canonical_unique {t : 𝟙_ C ⟶ (A)} (ht : LeftInvariant (M).f (ε₀) t)
    (e : t ≫ l.f = 𝟙 _) : t = canonicalIntegral k a h l nz := by
  have w := left_integrals k a h l nz (𝟙 (𝟙_ C))
  rw [unit_left k a] at w
  exact w.unique ⟨ht,e⟩ (canonical_spec k a h l nz)

end CatLib.FusionCenter.Integrals
