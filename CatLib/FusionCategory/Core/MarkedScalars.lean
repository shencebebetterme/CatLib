/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:32:17 +08:00
-/
module

public import CatLib.FusionCategory.Core.ScalarBraiding
public import CatLib.GroupTheory.IsotropicOrbit
public import CatLib.Models.GradedVec.Twist.MarkedBraiding
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Pointed.BraidedReconstruction

/-! # Scalar monodromy in marked pointed categories -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle.Marking
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec PointedBraiding
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4000
universe u v
variable {G k : Type u} [CommGroup G] [Field k]
  {C : Type v} [Category.{u} C] [PointedFusionCategory k C] [BraidedCategory C]
  {q : quadraticForms G kˣ} {X : G → C} (M : Marking q.val X)

include M

theorem simple (x : G) : Simple (X x) := by
  let : Simple (show Vec M.a from line k x) := inferInstanceAs (Simple (line k x))
  let := simple_obj M.E.equiv.functor (show Vec M.a from line k x)
  exact Simple.of_iso (M.lines x).some.symm

def tensorIso (x y : G) : X x ⊗ X y ≅ X (x*y) :=
  ((M.lines x).some.symm ⊗ᵢ (M.lines y).some.symm) ≪≫
    Functor.Monoidal.μIso M.E.equiv.functor _ _ ≪≫
    M.E.equiv.functor.mapIso (GradedVec.lineTensorIso k x y) ≪≫ (M.lines _).some

def oneIso : X 1 ≅ 𝟙_ C :=
  (M.lines 1).some.symm ≪≫ M.E.equiv.functor.mapIso
    (TwistedGradedVec.lineUnitIso M.a.val.1 (assoc M.a)) ≪≫
      (Functor.Monoidal.εIso M.E.equiv.functor).symm

theorem self (x : G) : (β_ (X x) (X x)).hom = (q.val x : k) • 𝟙 _ := by
  rw [← M.diag]
  exact self_iso (M.lines x).some.symm (self_map M.E.equiv.functor (self_line M.a x))

variable [IsAlgClosed k]

theorem double (x y : G) :
    (β_ (X x) (X y)).hom ≫ (β_ (X y) (X x)).hom = (bilinear q x y : k) • 𝟙 _ := by
  let := M.simple (x*y)
  let : Simple (X x ⊗ X y) := Simple.of_iso (M.tensorIso x y)
  let := M.simple (x*y*(x*y))
  let : Simple ((X x ⊗ X y) ⊗ (X x ⊗ X y)) :=
    Simple.of_iso ((M.tensorIso x y ⊗ᵢ M.tensorIso x y) ≪≫ M.tensorIso _ _)
  let s := split_of_isAlgClosed C k
  obtain ⟨b,h⟩ := exists_unit_smul_id (@s (X x ⊗ X y) inferInstance)
    (β_ (X x) (X y) ≪≫ β_ (X y) (X x))
  change (β_ (X x) (X y)).hom ≫ (β_ (X y) (X x)).hom = _ at h
  have t := self_tensor _ _ _ _ _ (M.self x) (M.self y) (crossing_of_double (double_swap h))
  have r := self_iso (M.tensorIso x y) (M.self _)
  have eq : q.val (x*y) = q.val x * q.val y * b :=
    Units.ext (smul_left_injective k (id_nonzero _) (r.symm.trans t))
  rw [PointedPicard.q_mul,mul_comm _ b] at eq
  rwa [mul_right_cancel eq]

attribute [local instance] Abelian.hasFiniteBiproducts

theorem injective (nd : IsMugerNondegenerate C) : Function.Injective (bilinear q) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  let := M.simple x
  let := BraidedFusionCategory.ofExisting k C
  have eq := (isMugerNondegenerate_iff k (C := C)).mp nd (SimpleClass.of (X x)) (by
    intro j
    obtain ⟨y,⟨i⟩⟩ := M.cover j.rep inferInstance
    have h := double_iso (SimpleClass.repOfIso (X x)) i.symm (M.double x y)
    rw [hx,MonoidHom.one_apply,Units.val_one,one_smul] at h
    exact h)
  exact M.unique ((SimpleClass.repOfIso (X x)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep eq) ≪≫ fusionUnitClassRepIso k ≪≫ M.oneIso.symm)

end CatLib.AbelianThreeCocycle.Marking
