/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:45:55 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SurfaceDefects
public import CatLib.FusionCategory.Resize
public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence
public import CatLib.TensorCategory.RankFiniteness.Transport
public import CatLib.FusionCategory.ModularExtension.Relative.ThreeFactors

/-! # Witt classes and folded products in independent object universes

Finite semisimplicity supplies a standard linear tensor model. Pull the
braiding back along its equivalence to define the Witt class in any
universe. A folded Deligne product can then be tested directly without
transporting or changing its algebra objects in the statement.

The defect criterion follows quantum-topology 4934c65, R1511,
copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace NondegenerateBraidedFusion
variable {k : Type} [Field k] (X : NondegenerateBraidedFusion k)

/-- Choose the ground field's Hom universe and keep the original braiding. -/
theorem exists_wittModel :
    ∃ M : Witt.Model k, Nonempty (LinearBraidedEquivalence k M.C X.C) := by
  obtain ⟨B,c,f,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k X.C
  let := e.inverseMonoidal
  let := BraidedCategory.ofFullyFaithful e.inverse
  let : e.symm.functor.Braided := braidedOfFullyFaithful e.inverse
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  let nd := Frobenius.nondegenerate_pullback k e.symm X.nd
  exact ⟨Witt.ofCategory k B nd, ⟨{ equiv := e.symm }⟩⟩

/-- The Witt class of a category of any size. -/
def wittClass [IsAlgClosed k] [CharZero k] : WittGroup k := Witt.classOf X.exists_wittModel.choose

/-- The class can be computed from any linear braided model. -/
theorem wittClass_eq [IsAlgClosed k] [CharZero k] {M : Witt.Model k}
    (e : LinearBraidedEquivalence k M.C X.C) : X.wittClass = Witt.classOf M :=
  Witt.of_equivalence (X := X.exists_wittModel.choose) (Y := M)
    (X.exists_wittModel.choose_spec.some.trans e.symm)

/-- No choice is visible on a standard Witt generator. -/
@[simp] theorem wittClass_model [IsAlgClosed k] [CharZero k] (M : Witt.Model k) :
    M.wittClass = Witt.classOf M :=
  wittClass_eq M (M := M) .refl

/-- Equivalent braided categories in possibly different universes define the same class. -/
theorem wittClass_congr [IsAlgClosed k] [CharZero k] {Y : NondegenerateBraidedFusion k}
    (e : LinearBraidedEquivalence k X.C Y.C) : X.wittClass = Y.wittClass :=
  wittClass_eq X (M := Y.exists_wittModel.choose) (Y.exists_wittModel.choose_spec.some.trans e.symm)

end NondegenerateBraidedFusion

/-- Pseudo-unitarity is intrinsic under linear monoidal equivalence. -/
theorem IsPseudoUnitary.of_equivalence {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear ℂ] (h : IsPseudoUnitary D) : IsPseudoUnitary C := by
  obtain ⟨t,ht⟩ := h
  let := SimpleClass.fintype ℂ C
  let s := simpleDoubleDualIso (C := C) ℂ
  exact ⟨s,(categoricalDimOfIso_equivalence ℂ s t e).trans
    (ht.trans (congrArg Complex.ofReal (fusionGlobalFPDim_equivalence ℂ e).symm))⟩

namespace Witt
universe a b c v
variable (X : NondegenerateBraidedFusion.{a,v} ℂ)
    (Y : NondegenerateBraidedFusion.{b,v} ℂ)

/-- The folded product exists in the universe containing both inputs. -/
theorem exists_folded_product :
    ∃ (P : Type (max 1 a b)) (_ : Category.{v} P) (_ : BraidedFusionCategory ℂ P)
      (T : X.C × Y.reverse.C ⥤ P) (_ : T.Monoidal), IsDeligneProduct ℂ T ∧ IsProdBraided T := by
  let := AdmitsFusion.ofExisting ℂ X.C
  let := AdmitsFusion.ofExisting ℂ Y.reverse.C
  obtain ⟨P,c,p,l,m,b,h,T,t,d,br,_⟩ :=
    FusionCategory.RelativeProduct.exists_isDeligneProduct
      (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr X.nd)
      (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr Y.reverse.nd)
  let := abelianOfPreadditive p h.abelian
  let := h.additive
  let := h.rigid.some
  let := h.laws
  let := FusionCategory.ofExisting ℂ P
  exact ⟨P,c,BraidedFusionCategory.ofExisting ℂ P,T,t,d,br⟩

/-- Every realization of the folded product admits a Lagrangian exactly
when the classes agree. For pseudo-unitary factors the center witness
can be required to come from a spherical fusion category. -/
theorem folded_product_criterion {P : Type c} [Category.{v} P] [BraidedFusionCategory ℂ P]
    (T : X.C × Y.reverse.C ⥤ P) [T.Monoidal] (h : IsDeligneProduct ℂ T) (hb : IsProdBraided T) :
    ((∃ L : Mon P, IsLagrangianAlgebra ℂ L.X) ↔ X.wittClass = Y.wittClass) ∧
    (IsPseudoUnitary X.C → IsPseudoUnitary Y.C →
      ((∃ L : Mon P, IsLagrangianAlgebra ℂ L.X) ↔
        ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B) (q : PivotalStructure B),
          q.IsSpherical ∧ Nonempty (LinearBraidedEquivalence ℂ P (Center B)))) := by
  let := AdmitsFusion.ofExisting ℂ X.C
  let := AdmitsFusion.ofExisting ℂ Y.reverse.C
  have nd : IsMugerNondegenerate P := hasTrivialMugerCenter_iff_isMugerNondegenerate.mp
    (hasTrivialMugerCenter_of_isDeligneProduct h hb
      (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr X.nd)
      (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr Y.reverse.nd))
  let Z : NondegenerateBraidedFusion ℂ := ⟨P,nd⟩
  obtain ⟨M,⟨i⟩⟩ := X.exists_wittModel
  obtain ⟨N,⟨j⟩⟩ := Y.exists_wittModel
  obtain ⟨O,⟨e⟩⟩ := Z.exists_wittModel
  let p : Product M N.reverse O := Product.ofDeligneModels (C := X) (D := Y.reverse)
    (P := Z) i j.reverse e.symm T h hb
  have transport : (∃ L : Mon P, IsLagrangianAlgebra ℂ L.X) ↔ HasLagrangian O := by
    constructor
    · rintro ⟨L,lag⟩
      exact ⟨e.symm.equiv.functor.mapMon.obj L, lag.map e.symm.equiv⟩
    · rintro ⟨L,lag⟩
      exact ⟨e.equiv.functor.mapMon.obj L, lag.map e.equiv⟩
  rw [X.wittClass_eq (M := M) i, Y.wittClass_eq (M := N) j]
  refine ⟨transport.trans p.hasLagrangian_iff_class_eq, fun hx hy => ?_⟩
  refine (transport.trans (p.hasLagrangian_iff_sphericalCenter
    (hx.of_equivalence i.equiv) (hy.of_equivalence j.equiv))).trans ?_
  constructor
  · rintro ⟨B,c,f,q,s,⟨g⟩⟩
    exact ⟨B,c,f,q,s,⟨e.symm.trans g⟩⟩
  · rintro ⟨B,c,f,q,s,⟨g⟩⟩
    exact ⟨B,c,f,q,s,⟨e.trans g⟩⟩

end Witt
end CatLib
