/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:45:53 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.TwistComparison
public import CatLib.FusionCategory.Center.Trace

/-! # Descent of balancing through a common braided form

It suffices to lift the eigenvalues of the twist to the common field.
Balancing is checked after the right embedding and transported along
the left embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TwistComparison FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K k l : Type} [Field K] [Field k] [Field l] [IsAlgClosed K] [IsAlgClosed k]
    [IsAlgClosed l] {B C D : Type 1} [Category.{0} B] [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] [BraidedFusionCategory l D]

omit [IsAlgClosed k] in
private theorem scalar_iso {V W : C} (i : V ≅ W) (a : 𝟭 C ≅ 𝟭 C) (z : k)
    (h : a.hom.app V = z • 𝟙 V) : a.hom.app W = z • 𝟙 W := by
  apply (cancel_epi i.hom).mp
  have eq : i.hom ≫ a.hom.app W = a.hom.app V ≫ i.hom := a.hom.naturality i.hom
  rw [eq,h]
  simp

omit [IsAlgClosed k] in
theorem BraidedBaseChange.map_eigen (a : BraidedBaseChange K k B C) (u : SimpleClass B → Kˣ)
    (b : 𝟭 C ≅ 𝟭 C) (h : ∀ j : SimpleClass B,
      b.hom.app (a.F.obj j.rep) = a.field (u j : K) • 𝟙 (a.F.obj j.rep)) (X : B) :
    a.F.map ((eigen K u).hom.app X) = b.hom.app (a.F.obj X) := by
  have eq : Functor.whiskerRight (eigen K u).hom a.F = Functor.whiskerLeft a.F b.hom := by
    apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := K)) a.F a.F
    intro i
    change a.F.map ((eigen K u).hom.app i.rep) = b.hom.app (a.F.obj i.rep)
    rw [eigen_app,a.map_smul,h]
    exact congrArg (fun f => a.field (u i : K) • f) (a.F.map_id i.rep)
  exact NatTrans.congr_app eq X

namespace CommonBraidedForm
variable (r : CommonBraidedForm k l C D)

omit [IsAlgClosed l] in
theorem lift_simple (i : SimpleClass C) : Simple (r.lift i) :=
  (r.left.simple_iff _).mpr (Simple.of_iso (r.leftIso i).symm)

def sourceLabel (j : SimpleClass r.B) : SimpleClass C :=
  let := (r.left.simple_iff j.rep).mp inferInstance
  SimpleClass.of (r.left.F.obj j.rep)

def liftIso (j : SimpleClass r.B) : r.lift (r.sourceLabel j) ≅ j.rep :=
  let := (r.left.simple_iff j.rep).mp inferInstance
  let := r.lift_simple (r.sourceLabel j)
  (r.left.iso_of_simple ((r.leftIso (r.sourceLabel j)).symm ≪≫
    SimpleClass.repOfIso (r.left.F.obj j.rep))).some

/-- The descended twist, with its action on chosen simple representatives. -/
theorem descend_twist (s : RibbonStructure D) (t : SimpleClass C → r.Kˣ)
    (h : ∀ i, r.right.field (t i : r.K) = twistScalar l s (r.labels i)) :
    ∃ b : BraidingTwist C, ∀ i : SimpleClass C,
      b.θ.hom.app i.rep = r.left.field (t i : r.K) • 𝟙 i.rep := by
  let u : SimpleClass r.B → r.Kˣ := fun j => t (r.sourceLabel j)
  let v : SimpleClass C → kˣ := fun i => Units.map r.left.field.toMonoidHom (t i)
  have left : ∀ X, r.left.F.map ((eigen r.K u).hom.app X) =
      (eigen k v).hom.app (r.left.F.obj X) := by
    apply r.left.map_eigen
    intro j
    exact scalar_iso (r.leftIso (r.sourceLabel j) ≪≫ r.left.F.mapIso (r.liftIso j))
      _ _ (eigen_app k v _)
  have right : ∀ X, r.right.F.map ((eigen r.K u).hom.app X) =
      s.θ.hom.app (r.right.F.obj X) := by
    apply r.right.map_eigen
    intro j
    unfold u
    rw [h]
    exact scalar_iso (r.rightIso (r.sourceLabel j) ≪≫ r.right.F.mapIso (r.liftIso j))
      _ _ (twistScalar_smul_id l s _).symm
  refine ⟨⟨eigen k v,?_⟩,eigen_app k v⟩
  intro X Y
  apply balanced_iso (r.left.F.objObjPreimageIso X) (r.left.F.objObjPreimageIso Y)
  apply (balanced_iff r.left.F _ _ left _ _).mp
  exact (balanced_iff r.right.F _ _ right _ _).mpr (s.tensor _ _)

end CommonBraidedForm
end CatLib
