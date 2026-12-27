/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:26:23 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ExtendTrivialization
public import CatLib.FusionCategory.Witt.LagrangianExtension
public import CatLib.FusionCategory.Witt.ParityEmbedding
public import CatLib.FusionCategory.Pointed.SizedWitness

/-! # Trivializing central representations on a Morita partner

A Tannakian subcategory of Z(C) supplies a connected étale algebra.
Extend it to a Lagrangian algebra L using the full-center theorem. The
new category of L-modules has center Z(C), and free induction sends
every object of the Tannakian subcategory to a sum of copies of L.

This combines the extension and modularization steps of DGNO 4.8
using the intrinsic Lagrangian extension theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter CentralCondensation
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

universe u v w
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type v} [Category.{w} C] [FusionCategory k C]
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- Every Tannakian subcategory of the Drinfeld center becomes a
subcategory of trivial underlying objects for a suitable Morita partner. -/
theorem exists_partner_trivializing_representation
    (F : FDRep k G ⥤ Center C) [F.Braided] [F.Additive] [F.Linear k] [F.Full] [F.Faithful] :
    ∃ M : FusionModel.{max v w,w,u} k,
      ∃ e : LinearBraidedEquivalence k (Center C) (Center M.carrier),
        ∀ V, IsSumOfTensorUnits ((e.equiv.functor.obj (F.obj V)).1) := by
  let D := Center C
  let A := Deequivariantization.algebra F
  have et := Deequivariantization.functionAlgebra_connectedEtale F
  let := et.1.1
  obtain ⟨B,lag,⟨i⟩⟩ := IsConnectedEtaleAlgebraObject.exists_fullCenter_extension A et
  let L := (FullCenter.ofFusion k B.X).obj
  let := lag.1.1.1
  have sums (V : FDRep k G) :
      IsSumOfTensorUnits ((rightModuleMonad L).free.obj (F.obj V)) :=
    RightModules.free_sum_of_extension i.hom et lag.1 _ (Deequivariantization.free_isSumOfTensorUnits F V)
  let original : BraidedCategory D := inferInstance
  let comm := RightModules.commutative_reverse L
  let nr := nondegenerate_reverse (isMugerNondegenerate_center (C := C) k)
  let := reverseBraiding D
  let := comm
  have rev : IsLagrangianAlgebra k L := ⟨⟨⟨comm,lag.1.1.2⟩,lag.1.2⟩,lag.2⟩
  let := RightModules.rigid k L rev.1.1.2
  let := RightModules.fusion k L rev.1
  let M : FusionModel.{max v w,w,u} k :=
    { carrier := RightModules L, fusion := RightModules.fusion k L rev.1 }
  let : MonoidalPreadditive M.carrier := M.fusion.monoidalPreadditive
  let J := induction L
  let : J.IsEquivalence := lagrangian_induction k L rev nr
  let brJ := inductionBraided L
  let addJ := inductionAdditive k L
  let linJ := inductionLinear k L
  refine ⟨M,@LinearBraidedEquivalence.mk k _ D _ _ _ _ _ original _ _ _ _ _
    J.asEquivalence brJ addJ linJ,?_⟩
  intro V
  obtain ⟨n,⟨s⟩⟩ := sums V
  exact ⟨n,⟨(inductionForgetIso L).app (F.obj V) ≪≫ s⟩⟩

end CatLib
