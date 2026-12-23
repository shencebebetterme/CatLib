/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:01:41 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Fourier.Semisimple
public import CatLib.FusionCategory.Characters.Fourier.Pairing

/-! # Fourier transformation in a unimodular finite tensor category without pivotality -/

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

/-- Pull back the action on the dual object along the mate equivalence. -/
def pullDual (t : End (𝟭 C)) : End (𝟭 C) := End.of {
  app X := (rightAdjointMateEquiv X X).symm (t.asHom.app (Xᘁ : C))
  naturality X Y f := by
    apply (rightAdjointMateEquiv X Y).injective
    simp only [rightAdjointMateEquiv_apply,comp_rightAdjointMate]
    erw [← rightAdjointMateEquiv_apply,Equiv.apply_symm_apply,
      ← rightAdjointMateEquiv_apply ((rightAdjointMateEquiv X X).symm _),
      Equiv.apply_symm_apply]
    exact (t.asHom.naturality (rightAdjointMate f)).symm }

omit [IsAlgClosed k] in
theorem pull_mate (t : End (𝟭 C)) (X : C) :
    rightAdjointMate ((pullDual k t).asHom.app X) = t.asHom.app (Xᘁ : C) := by
  rw [← rightAdjointMateEquiv_apply]
  exact (rightAdjointMateEquiv X X).apply_symm_apply _

def pullLinear : End (𝟭 C) →ₗ[k] End (𝟭 C) where
  toFun := pullDual k
  map_add' t s := by
    apply End.ext
    ext X
    apply (rightAdjointMateEquiv X X).injective
    rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
    change rightAdjointMate ((pullDual k (t+s)).asHom.app X) =
      rightAdjointMate ((pullDual k t).asHom.app X + (pullDual k s).asHom.app X)
    have add (f g : X ⟶ X) : rightAdjointMate (f+g) =
        rightAdjointMate f + rightAdjointMate g := by simp [rightAdjointMate]
    rw [add,pull_mate,pull_mate,pull_mate]
    rfl
  map_smul' c t := by
    apply End.ext
    ext X
    apply (rightAdjointMateEquiv X X).injective
    rw [rightAdjointMateEquiv_apply,rightAdjointMateEquiv_apply]
    change rightAdjointMate ((pullDual k (c • t)).asHom.app X) =
      rightAdjointMate (c • (pullDual k t).asHom.app X)
    have sm (f : X ⟶ X) : rightAdjointMate (c • f) =
        c • rightAdjointMate f := by simp [rightAdjointMate]
    rw [sm,pull_mate,pull_mate]
    rfl

omit [IsAlgClosed k] in
theorem pull_injective : Function.Injective (pullLinear (C := C) k) := by
  intro t s w
  apply End.ext
  ext X
  let i := rightDualIso (RightRigidCategory.rightDual (ᘁX)).exact
    (LeftRigidCategory.leftDual X).exact
  have aux (Y : C) : t.asHom.app (Yᘁ : C) = s.asHom.app (Yᘁ : C) := by
    rw [← pull_mate k,← pull_mate k s]
    exact congrArg (fun y : End (𝟭 C) => rightAdjointMate (y.asHom.app Y)) w
  have e := aux (ᘁX : C)
  apply (cancel_epi i.hom).mp
  exact (t.asHom.naturality i.hom).trans ((congrArg (· ≫ i.hom) e).trans
    (s.asHom.naturality i.hom).symm)

/-- Conjugation by duality on the central elements of the adjoint algebra. -/
def antipodal : (𝟙_ C ⟶ (A)) ≃ₗ[k] (𝟙_ C ⟶ (A)) := by
  let e := naturalAction k a
  let := e.finiteDimensional
  let i := LinearEquiv.ofBijective (pullLinear (C := C) k)
    ⟨pull_injective k,LinearMap.injective_iff_surjective.mp (pull_injective k)⟩
  exact e.trans (i.symm.trans e.symm)

omit [IsAlgClosed k] in
theorem antipodal_action (x : 𝟙_ C ⟶ (A)) (X : C) :
    operate k a (antipodal k a x) (Xᘁ : C) = rightAdjointMate (operate k a x X) := by
  have t : pullDual k (naturalAction k a (antipodal k a x)) = naturalAction k a x := by
    unfold antipodal
    simp only [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (pullLinear k) _) _
  rw [← naturalAction_app,← naturalAction_app,← pull_mate k,t]

/-- Definition 5.8 with inverse given by (5.17) followed by inverse dual conjugation. -/
def fourierTransform : (𝟙_ C ⟶ (A)) ≃ₗ[k] ((A) ⟶ 𝟙_ C) :=
  (antipodal k a).trans (twistedFourier k a l (perfect k a h l nz))

theorem fourier_inverse (f : (A) ⟶ 𝟙_ C) :
    (fourierTransform k a h l nz).symm f =
      (antipodal k a).symm (first (underlyingPairing k a h l nz) f) := by
  rw [fourierTransform,LinearEquiv.symm_trans_apply,twisted_inverse]

end CatLib.FusionCenter.Integrals
