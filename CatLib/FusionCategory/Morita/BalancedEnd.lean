/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:05:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.MatrixEnd
public import CatLib.TensorCategory.Module.RelativeTensorHom
public import CatLib.FusionCategory.Dimension.NormalizedTrace

/-! # The projection to the internal end is the balanced quotient -/

@[expose] public section
noncomputable section
namespace CatLib.FrobeniusPairing.MatrixEnd
open CategoryTheory Limits MonoidalCategory MonObj FusionCenter RightModules
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  {p : PivotalStructure C} {A : C} [MonObj A] (h : Nondegenerate p A)
  {M : RightModules A} {H : C} (a : ModuleInternalHom C M M H)
local notation "J" => M.A
local notation "D" => (M.Aᘁ : C)
local notation "W" => M.A ⊗ (M.Aᘁ : C)

attribute [local instance] Abelian.hasFiniteBiproducts

private theorem trace_ext (p : PivotalStructure C) {X Y : C} {f g : X ⟶ Y}
    (h : ∀ b : Y ⟶ X, p.leftTrace (b ≫ f) = p.leftTrace (b ≫ g)) : f = g := by
  let t (a : X ⟶ Y) : X ⊞ Y ⟶ X ⊞ Y := biprod.fst ≫ a ≫ biprod.inr
  have eq : t f = t g := by
    apply (cancel_mono (p.iso.app _).hom).mp
    apply quantumDimension_ext k p.iso
    intro a
    rw [← Category.assoc a (t f),← Category.assoc a (t g)]
    apply congrArg (TensorCategory.unitEndEquiv C k).symm
    apply End.ext
    change p.leftTrace (a ≫ t f) = p.leftTrace (a ≫ t g)
    simp only [t,PivotalStructure.leftTrace,← Category.assoc]
    rw [pivotalEndTrace_cyclic _ _ biprod.inr,pivotalEndTrace_cyclic _ _ biprod.inr]
    simpa only [Category.assoc] using h (biprod.inr ≫ a ≫ biprod.fst)
  simpa [t] using congrArg (fun a => biprod.inl ≫ a ≫ biprod.snd) eq

@[instance_reducible] def left (p : PivotalStructure C) (X : C) : HasLeftDual X where
  leftDual := Xᘁ
  exact := reversePairing p X

/-- Postcomposing the projector against any test map gives averaging
for the opposite Hom space under tensor-dual adjunction. -/
theorem adjoint_projection {X : C} (g : W ⟶ X) :
    letI := reversePairing p (J)
    let u := tensorRightHomEquiv (J) (D) (J) X
    proj h a ≫ inc a ≫ g = u.symm (averageHom h M (tensorModule A X M) (u g)).f := by
  let := reversePairing p (J)
  let u := tensorRightHomEquiv (J) (D) (J) X
  let v := tensorRightHomEquiv X (J) (D) (J)
  apply trace_ext k p
  intro b
  have eq : v.symm (b ≫ proj h a ≫ inc a) =
      (averageHom h (tensorModule A X M) M (v.symm b)).f := by
    rw [← Category.assoc,uncurry,projected]
  have tr (y : X ⟶ W) (z : W ⟶ X) :
      p.leftTrace (y ≫ z) = p.leftTrace (v.symm y ≫ u z) := by
    refine Eq.symm ((transpose_trace p (v.symm y) (u z)).trans ?_)
    rw [show tensorRightHomEquiv X (J) (D) (J) (v.symm y) = y from v.apply_symm_apply y,
      show (tensorRightHomEquiv (J) (D) (J) X).symm (u z) = z from u.symm_apply_apply z]
  rw [← Category.assoc (proj h a),← Category.assoc b,tr,tr b,eq]
  exact (averageHom_adjoint h (tensorModule A X M) M (v.symm b) (u g)).trans
    (by erw [u.apply_symm_apply])

theorem balanced_iff {X : C} (g : W ⟶ X) :
    letI := left k p (J)
    letI := dualAction M
    relativeTensor.Balanced M.action g ↔ proj h a ≫ inc a ≫ g = g := by
  let := left k p (J)
  let := dualAction M
  let := reversePairing p (J)
  let u := tensorRightHomEquiv (J) (D) (J) X
  rw [adjoint_projection k h a]
  have w := balanced_iff_rightLinear M M (u g)
  change relativeTensor.Balanced M.action (u.symm (u g)) ↔ _ at w
  rw [u.symm_apply_apply] at w
  rw [w]
  constructor
  · intro lin
    let f : M ⟶ tensorModule A X M := ⟨u g,lin⟩
    change u.symm (averageHom h M (tensorModule A X M) f.f).f = g
    rw [averageHom_fixed]
    exact u.symm_apply_apply g
  · intro eq
    let f := averageHom h M (tensorModule A X M) (u g)
    have y : f.f = u g := (u.symm_apply_eq).mp eq
    rw [← y]
    exact f.h

end CatLib.FrobeniusPairing.MatrixEnd
