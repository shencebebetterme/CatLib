/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:58:47 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.IdentityRing
public import Mathlib.Tactic.TFAE
public import CatLib.FusionCategory.Integrals.Maschke
public import CatLib.FusionCategory.Integrals.ModularCharacter

/-! # The natural action of an integral detects semisimplicity -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "U" => I.obj (𝟙_ C)
local notation "A" => Sigma.fst (U)
local notation "M" => MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "u₀" => MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

/-- Proposition 5.2. -/
theorem trivial_iff (X : C) :
    IsSumOfTensorUnits X ↔ adjointAction k a X = (ε₀) ▷ X ≫ (λ_ X).hom := by
  refine ⟨fun t => ?_,trivial_of_action k a⟩
  have e := action_sum k a t isTensorInvertible_unit
  rw [(character_eq_counit k a isTensorInvertible_unit).mpr ⟨Iso.refl _⟩] at e
  apply (cancel_epi ((A) ◁ (ρ_ X).hom)).mp
  erw [action_natural,e,whisker_exchange_assoc,leftUnitor_naturality,assoc]

/-- The map from central elements to endomorphisms of the identity in (3.13). -/
def naturalAction : (𝟙_ C ⟶ (A)) ≃ₗ[k] End (𝟭 C) :=
  (CentralEnd.inductionHomEquiv k a (𝟙_ C) (𝟙_ C)).trans <|
    (Linear.homCongr k (leftUnitorNatIso C) (rightUnitorNatIso C)).trans End.linearEquiv.symm

omit [IsAlgClosed k] in
theorem naturalAction_app (x : 𝟙_ C ⟶ (A)) (X : C) :
    (naturalAction k a x).asHom.app X = operate k a x X := by
  change ((λ_ X).inv ≫ (CentralEnd.inductionHomEquiv k a (𝟙_ C) (𝟙_ C) x).app X) ≫
    (ρ_ X).hom = _
  rw [assoc,inductionHomEquiv_action,operate]

omit [IsAlgClosed k] in
theorem naturalAction_mul (x y : 𝟙_ C ⟶ (A)) :
    naturalAction k a ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (M).f) =
      naturalAction k a x * naturalAction k a y := by
  apply End.ext
  ext X
  change (naturalAction k a _).asHom.app X =
    (naturalAction k a y).asHom.app X ≫ (naturalAction k a x).asHom.app X
  rw [naturalAction_app,naturalAction_app,naturalAction_app]
  unfold operate
  erw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,adjointAction_mul]
  erw [tensorHom_def',comp_whiskerRight,assoc (((𝟙_ C) ◁ y) ▷ X),
    associator_naturality_left_assoc,← whisker_exchange_assoc]
  monoidal

variable {t : 𝟙_ C ⟶ (I.obj (𝟙_ C)).1}

omit [IsAlgClosed k] in
theorem square_of_zero (ht : UnitIntegral a t) (z : t ≫ (ε₀) = 0) :
    naturalAction k a t * naturalAction k a t = 0 := by
  apply End.ext
  ext X
  change (naturalAction k a t).asHom.app X ≫ (naturalAction k a t).asHom.app X = 0
  erw [naturalAction_app,operate_square k a ht,z]
  simp

/-- Proposition 5.6 for either handedness of an integral. -/
theorem semisimple_iff (ht : UnitIntegral a t) (n : t ≠ 0) :
    List.TFAE [∀ X : C, IsFiniteSemisimple X, IsSemisimpleRing (End (𝟭 C)),
      ¬ IsNilpotent (naturalAction k a t), t ≫ (ε₀) ≠ 0] := by
  tfae_have 1 → 2 := by
    intro ss
    let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
    exact Semisimple.identity_semisimple k (split_of_isAlgClosed C k) ss
  tfae_have 2 → 4 := by
    intro h z
    apply n
    apply (naturalAction k a).injective
    rw [map_zero]
    exact Semisimple.square_zero_identity _ (square_of_zero k a ht z)
  tfae_have 4 → 3 := by
    rintro h ⟨m,e⟩
    have w (j : ℕ) : IsIso ((naturalAction k a t ^ j).asHom.app (𝟙_ C)) := by
      have i : Simple (𝟙_ C) := RingCategory.simpleUnit k
      have : IsIso (operate k a t (𝟙_ C)) := by
        rw [operate_one]
        exact (isIso_iff_nonzero _).mpr h
      induction j with
      | zero => exact inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
      | succ j ih =>
        rw [pow_succ]
        change IsIso ((naturalAction k a t).asHom.app (𝟙_ C) ≫
          (naturalAction k a t ^ j).asHom.app (𝟙_ C))
        rw [naturalAction_app]
        infer_instance
    have v := w m
    rw [e] at v
    let := RingCategory.simpleUnit (C := C) k
    change IsIso (0 : 𝟙_ C ⟶ 𝟙_ C) at v
    exact (isIso_iff_nonzero _).mp v rfl
  tfae_have 3 → 4 := fun h z => h ⟨2,by rw [sq,square_of_zero k a ht z]⟩
  tfae_have 4 → 1 := semisimple_of_augmentation k a ht
  tfae_finish

end CatLib.FusionCenter.Integrals
