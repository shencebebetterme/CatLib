/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:15:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernelExistence
public import CatLib.CategoryTheory.Abelian.DeligneKernelReindex
public import CatLib.CategoryTheory.Abelian.DeligneKernelFactors
public import CatLib.TensorCategory.Center.Finite
public import CatLib.TensorCategory.Center.FactorizationOrder

/-! # Composition factors of the coend of a left exact functor -/

@[expose] public section
noncomputable section
namespace CatLib.CoendFactors
open CategoryTheory MonoidalCategory Limits Opposite DeligneTensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance 2000] RightRigidCategory.rightDual
universe v
variable {k : Type v} [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [FiniteAbelianCategory k E]
  (T : DeligneTensorProduct.{v,v+1} k C C E) (F : C ⥤ C) [F.Linear k] [PreservesFiniteLimits F]

/-- The quasi-inverse of right duality supplies a left dual, with no pivotal structure. -/
@[instance_reducible] def pairing (X : C) : ExactPairing ((rightDualEquivalence C).inverse.obj (op X)) X := by
  let Y := (rightDualEquivalence C).inverse.obj (op X)
  let i : X ≅ (Yᘁ : C) := ((rightDualEquivalence C).counitIso.app (op X)).unop
  exact exactPairingCongrRight i

/-- The bifunctor sending (X,Y) to the left dual of X paired with F(Y). -/
abbrev diagram : Cᵒᵖ ⥤ C ⥤ E :=
  Functor.curry.obj ((rightDualEquivalence C).inverse.prod F ⋙ T.tensor.obj)

theorem represented : ∃ A : E, Nonempty (T.swap.HomKernel A
    ((rightDualEquivalence C).functor.leftOp ⋙ F)) := by
  let R := (rightDualEquivalence C).functor.leftOp
  let : R.Additive := {
    map_add := by
      intro X Y f g
      change (f.unop + g.unop)ᘁ = f.unopᘁ + g.unopᘁ
      simp [rightAdjointMate,Preadditive.add_comp,Preadditive.comp_add] }
  let : R.Linear k := {
    map_smul := by
      intro X Y f r
      change (r • f.unop)ᘁ = r • f.unopᘁ
      simp [rightAdjointMate,Linear.smul_comp,Linear.comp_smul] }
  let : PreservesFiniteLimits R := inferInstanceAs
    (PreservesFiniteLimits (rightDualEquivalence C).functor.leftOp)
  exact T.swap.exists_homKernel (R ⋙ F)

theorem exists_coend : HasCoend (diagram T F) := by
  obtain ⟨A,⟨h⟩⟩ := represented T F
  exact ⟨⟨_,HomKernel.entriesColimit (rightDualEquivalence C) F h⟩⟩

/-- Shimizu, Theorem 4.11. The coefficient at the exterior pair (i,j)
is the j-th composition multiplicity of F applied to the right dual of Pᵢ. -/
theorem factors [IsAlgClosed k] [Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C) :
    letI := exists_coend T F
    objectGrothendieckClass k (coend (diagram T F)) =
      ∑ p : SimpleClass C × SimpleClass C,
        objectGrothendieckClass k (F.obj ((P.obj p.1)ᘁ)) p.2 •
          objectGrothendieckClass k (T.tensor.obj.obj (p.1.rep,p.2.rep)) := by
  let := exists_coend T F
  obtain ⟨A,⟨h⟩⟩ := represented T F
  let s : ColimitCocone (multispanIndexCoend (diagram T F)).multispan :=
    ⟨_,HomKernel.entriesColimit (rightDualEquivalence C) F h⟩
  let i : coend (diagram T F) ≅ A := colimit.isoColimitCocone s
  rw [objectGrothendieckClass_iso k i,h.class_sum P]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

end CatLib.CoendFactors
