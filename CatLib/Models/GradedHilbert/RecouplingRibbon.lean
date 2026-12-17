/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:26:15 +08:00
-/
module

public import CatLib.Models.GradedHilbert.Ribbon
public import CatLib.TensorCategory.Ribbon.Pairing
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # Ribbon structures on the Hilbert realization of fusion channels

Forgetting the bases preserves tensor products strictly. Exact pairings and
ribbon closures can therefore be computed on the underlying graded spaces.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionChannels
namespace CatLib.GradedHilbert

variable {I : Type} [Fintype I] [DecidableEq I] {N : FusionChannels I}

/-- Graded Hilbert spaces with the tensor product and associator specified by `A`.
The recoupling system is part of the carrier, so different choices may coexist. -/
def Recoupled (A : N.Recoupling ℂ) := GradedHilbert I

namespace Recoupled
variable (A : N.Recoupling ℂ)

instance : Category (Recoupled A) := inferInstanceAs (Category (GradedHilbert I))
instance : MonoidalCategory (Recoupled A) := monoidal A

/-- The strong monoidal equivalence forgets the Hilbert bases. -/
def forget : Recoupled A ⥤ A.Space := toRecoupling A

instance : (forget A).Faithful := inferInstanceAs (toRecoupling A).Faithful
instance : (forget A).Full := inferInstanceAs (toRecoupling A).Full
instance : (forget A).IsEquivalence := inferInstanceAs (toRecoupling A).IsEquivalence
instance : (forget A).Monoidal := forget_monoidal A

/-- The underlying functor is strict on objects and on tensor products of maps. -/
@[simp] theorem forget_tensorHom {X Y Z W : Recoupled A} (f : X ⟶ Y) (g : Z ⟶ W) :
    (forget A).map (f ⊗ₘ g) = (forget A).map f ⊗ₘ (forget A).map g := rfl

/-- Lift an exact pairing without altering its cup or cap on the graded spaces. -/
@[instance_reducible] def pairing {X Y : Recoupled A} (p : ExactPairing ((forget A).obj X) ((forget A).obj Y)) :
    ExactPairing X Y := by
  letI := p
  exact ExactPairing.ofFaithful (forget A) (InducedCategory.homMk p.evaluation')
    (InducedCategory.homMk p.coevaluation') (by change p.evaluation' = 𝟙 _ ≫ p.evaluation' ≫ 𝟙 _; simp)
    (by change p.coevaluation' = 𝟙 _ ≫ p.coevaluation' ≫ 𝟙 _; simp)

/-- Put Hilbert bases on the already chosen left and right dual spaces. -/
@[instance_reducible] def rigid [RigidCategory A.Space] : RigidCategory (Recoupled A) where
  rightDual X := { rightDual := ofGraded (((forget A).obj X)ᘁ : A.Space)
                   exact := pairing A (inferInstance : ExactPairing _ (((forget A).obj X)ᘁ)) }
  leftDual X := { leftDual := ofGraded (ᘁ((forget A).obj X) : A.Space)
                  exact := pairing A (inferInstance : ExactPairing (ᘁ((forget A).obj X)) _) }

variable [BraidedCategory A.Space]

/-- The crossing on Hilbert spaces has precisely the underlying graded crossing. -/
instance braided : BraidedCategory (Recoupled A) :=
  BraidedCategory.ofFaithful (forget A)
    (fun X Y => InducedCategory.isoMk (β_ ((forget A).obj X) ((forget A).obj Y)))
    (fun X Y => by
      let b := (β_ ((forget A).obj X) ((forget A).obj Y)).hom
      change 𝟙 _ ≫ b = b ≫ 𝟙 _
      simp)

@[simp] theorem forget_braiding (X Y : Recoupled A) :
    (forget A).map (β_ X Y).hom = (β_ ((forget A).obj X) ((forget A).obj Y)).hom := rfl

variable [RigidCategory A.Space]

/-- Lift the chosen ribbon twist. The characterization by evaluation makes this
construction independent of the choice of right duals on Hilbert spaces. -/
def ribbon [RigidCategory (Recoupled A)] (r : RibbonStructure A.Space) : RibbonStructure (Recoupled A) := by
  let t : BraidingTwist (Recoupled A) :=
    { θ := NatIso.ofComponents (fun X => InducedCategory.isoMk (r.θ.app ((forget A).obj X)))
             (fun f => (forget A).map_injective (r.θ.hom.naturality ((forget A).map f)))
      tensor := fun X Y => (forget A).map_injective (r.tensor ((forget A).obj X) ((forget A).obj Y)) }
  refine ⟨t, t.isRibbon_of_evaluation fun X => ?_⟩
  let Y := (Xᘁ : Recoupled A)
  let p : ExactPairing ((forget A).obj X) ((forget A).obj Y) :=
    { evaluation' := (forget A).map (ε_ X Y)
      coevaluation' := (forget A).map (η_ X Y)
      evaluation_coevaluation' := congrArg (forget A).map (ExactPairing.evaluation_coevaluation X Y)
      coevaluation_evaluation' := congrArg (forget A).map (ExactPairing.coevaluation_evaluation X Y) }
  exact (forget A).map_injective (r.twist_evaluation p)

/-- Forgetting bases takes a closed Hilbert ribbon to its original graded trace. -/
theorem forget_trace [RigidCategory (Recoupled A)] (r : RibbonStructure A.Space)
    {X : Recoupled A} (f : X ⟶ X) :
    (forget A).map ((ribbon A r).trace f).asHom = (r.trace ((forget A).map f)).asHom := by
  let Y : Recoupled A := ofGraded (((forget A).obj X)ᘁ : A.Space)
  let p : ExactPairing X Y := pairing A (inferInstance : ExactPairing ((forget A).obj X) (((forget A).obj X)ᘁ))
  have left := congrArg (forget A).map ((ribbon A r).trace_eq_closure_of_pairing p f)
  exact left.trans (r.trace_eq_closure ((forget A).map f)).symm

end Recoupled
end CatLib.GradedHilbert
