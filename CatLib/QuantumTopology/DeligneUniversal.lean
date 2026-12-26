/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:41:37 +08:00
-/
module

public import CatLib.QuantumTopology.Deligne
public import CatLib.CategoryTheory.Abelian.DeligneHom
import CatLib.CategoryTheory.Semisimple.Multiplicity

/-! # The two descriptions of the semisimple Deligne product

On split finite semisimple sources the right-exact universal property
and the description by Hom spaces and biproducts determine one another.
No monoidal structures or semisimplicity assumptions on the target are
needed. We keep track of the original exterior functor on morphisms.
-/

public section
namespace CatLib.QuantumTopology
open CategoryTheory Limits DeligneTensorProduct
open scoped CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u

variable {k I J : Type u} [Field k] [Finite I] [Finite J]
    {C D A P : Type (u+1)} [Category.{u} C] [Category.{u} D] [Category.{u} A] [Category.{u} P]
    [Abelian C] [Abelian D] [Abelian A] [Abelian P] [Linear k C] [Linear k D] [Linear k A] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C D P) (H : RightExactBilinearFunctor k C D A)

/-- Full faithfulness on the Deligne product identifies the actual map
on each tensor product of Hom spaces, also beyond the semisimple case. -/
theorem homEquivOfLift [EnoughProjectives C] [EnoughProjectives D] [EnoughProjectives P]
    (h : (T.lift H).obj.FullyFaithful) (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (H.obj.obj (X,Y) ⟶ H.obj.obj (X',Y')),
      ∀ f g, e (f ⊗ₜ[k] g) = H.obj.map (f ×ₘ g) := by
  let L := T.lift H
  let : L.obj.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : L.obj.Linear k := L.property.2
  let a := T.liftIso H
  refine ⟨T.homEquiv X X' Y Y' ≪≫ₗ LinearEquiv.ofBijective (L.obj.mapLinearMap k)
    h.homEquiv.bijective ≪≫ₗ Linear.homCongr k (a.app _) (a.app _), fun f g => ?_⟩
  simp only [LinearEquiv.trans_apply, homEquiv_tmul, Linear.homCongr_apply]
  change (a.inv.app _ ≫ (T.tensor.obj ⋙ (T.lift H).obj).map (f ×ₘ g)) ≫ a.hom.app _ = _
  rw [Category.assoc, a.hom.naturality, Iso.inv_hom_id_app_assoc]

omit [Finite I] in
private theorem enoughViaGrading {S : Type (u+1)} [Category.{u} S]
    (e : S ≌ GradedVec k I) : EnoughProjectives S := by
  let (X : S) : Projective X := (e.map_projective_iff X).mp inferInstance
  exact ⟨fun X => ⟨{ p := X, f := 𝟙 X }⟩⟩

variable [LocallyFinite k C] [LocallyFinite k D]
    (c : I ≃ SimpleClass C) (d : J ≃ SimpleClass D)
    (sc : IsSplit k C) (sd : IsSplit k D)
    (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y)
include c d sc sd hc hd

/-- The inverse direction of `deligneLift`. Decompose a preimage into
simple objects of the chosen Deligne model and move the decomposition
through the extension and its universal comparison. -/
theorem deligneOfLift (h : (T.lift H).obj.IsEquivalence) :
    CatLib.TensorCategory.IsDeligneProduct k H.obj := by
  let L := (T.lift H).obj
  let : L.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift H).property.1
  let b := simpleEquiv c d sc sd hc hd T
  let cmp := T.comparison (ofSplitSemisimple c d sc sd hc hd)
  let := enoughViaGrading (SimpleClass.gradedEquivalence c sc hc)
  let := enoughViaGrading (SimpleClass.gradedEquivalence d sd hd)
  let := enoughViaGrading cmp
  refine ⟨inferInstance, homEquivOfLift T H (.ofFullyFaithful L), fun Z => ?_⟩
  let : cmp.functor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift _).property.1
  obtain ⟨n, v, ⟨a⟩⟩ := (isFiniteSemisimple_of_equivalence cmp
    (GradedVec.semisimple k) (L.objPreimage Z)).exists_rep_decomposition
  let V (i : Fin n) := (v i).rep
  let X (i : Fin n) := (c (b.symm (v i)).1).rep
  let Y (i : Fin n) := (d (b.symm (v i)).2).rep
  let U (i : Fin n) := H.obj.obj (X i, Y i)
  let e (i : Fin n) : L.obj (V i) ≅ U i :=
    L.mapIso (eqToIso (congrArg SimpleClass.rep (b.apply_symm_apply (v i)).symm) ≪≫
      simpleEquivRepIso c d sc sd hc hd T (b.symm (v i))) ≪≫ (T.liftIso H).app _
  exact ⟨n, X, Y, biproduct.bicone U, ⟨biproduct.isBilimit U⟩,
    ⟨(biproduct.mapIso e).symm ≪≫ (L.mapBiproduct V).symm ≪≫ L.mapIso a.symm ≪≫
      L.objObjPreimageIso Z⟩⟩

theorem deligne_iff_lift :
    CatLib.TensorCategory.IsDeligneProduct k H.obj ↔ (T.lift H).obj.IsEquivalence :=
  ⟨deligneLift T H c d sc sd hc hd, deligneOfLift T H c d sc sd hc hd⟩

end CatLib.QuantumTopology
