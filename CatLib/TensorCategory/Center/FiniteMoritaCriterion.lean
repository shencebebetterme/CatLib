/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:49:56 +08:00
-/
module

public import CatLib.TensorCategory.Center.SimpleModuleCenter
public import CatLib.FusionCategory.Center.LagrangianTransport

/-! # Morita equivalence detected by the center

The corrected proof of EGNO 8.12.3 is Ostrik–Utiralova, *A non-semisimple
Witt class*, Theorem 5.13 and Corollary 5.14. Pass to a simple quotient
of the forgotten algebra, whose modules form an exact module category.
The full center receives a monomorphism from the transported algebra.
After identifying the full center with the canonical algebra of the
reversed module dual, equality of FP dimensions makes this an isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]

namespace CentralEnd
variable {I : B ⥤ Center B} (a : Center.forget B ⊣ I)
    (E : LinearBraidedEquivalence k (Center B) (Center C))
    {A : Mon C} [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]
    (p : (Center.forget C).mapMon.obj (transportedAlgebra a E) ⟶ A) [Epi p.hom]

local notation "R" => RightModules A.X
local notation "D" => DualModuleCategory C (RightModules A.X) k

include p in
/-- A simple quotient of the underlying algebra determines the Morita witness. -/
theorem morita_of_simple_quotient (nz : ¬ IsZero A.X) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := Bimodule.linearModuleCategory k A
  let := Bimodule.finiteTensorOfSimple k A
  let := FiniteTensorCategory.reverseTensor k (DualModuleCategory C R k)
  let := finiteTensor k C
  let (X : C) : PreservesFiniteColimits (actionLeft R X) := (actionLeft_exact X).2
  let h := faithful_modules k A nz
  let F := centerAction C R k
  let G := CenterOpposite.functor (DualModuleCategory C R k)
  let : F.IsEquivalence := centerActionIsEquivalenceOfFaithful k h
  let K := E.trans (moduleCenterEquivalence k h)
  let P := FullCenter.ofAdjunction A.X (finiteAdjunction k C).2
  let b := (finiteAdjunction k (DualModuleCategory C R k)).2
  let c := (finiteAdjunction k (D)ᴹᵒᵖ).2
  let j := fullCenterMap a E p P
  have : Mono j.hom := fullCenterMap_mono a E p P nz
  let i : F.mapMon.obj (Mon.mk P.obj) ⟶ TensorFunctor.inducedUnitAlgebra b :=
    { hom := FullCenter.canonicalComparison k P b }
  let t : G.mapMon.obj (TensorFunctor.inducedUnitAlgebra b) ⟶ TensorFunctor.inducedUnitAlgebra c :=
    { hom := CenterOpposite.comparison b c }
  let m := G.mapMon.map (F.mapMon.map j ≫ i) ≫ t
  have : Mono m.hom := by
    change Mono (G.map (F.map j.hom ≫ FullCenter.canonicalComparison k P b) ≫
      CenterOpposite.comparison b c)
    infer_instance
  let e : transportedAlgebra a K ≅ G.mapMon.obj (F.mapMon.obj (transportedAlgebra a E)) :=
    (Functor.mapMonCompIso (F := E.equiv.functor) (G := F ⋙ G)).app (TensorFunctor.inducedUnitAlgebra a) ≪≫
      (Functor.mapMonCompIso (F := F) (G := G)).app (transportedAlgebra a E)
  let : Mono (e.hom ≫ m).hom := inferInstanceAs (Mono (e.hom.hom ≫ m.hom))
  exact morita_of_canonical_embedding a K c (e.hom ≫ m) (morita_reverse_dual k A)

end CentralEnd

/-- EGNO 8.12.3, reverse direction for finite tensor categories in any
characteristic over the standing algebraically closed base field. -/
theorem LinearBraidedEquivalence.moritaOfFiniteCenters
    (E : LinearBraidedEquivalence k (Center B) (Center C)) :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B := by
  let a := (CentralEnd.finiteAdjunction k B).2
  obtain ⟨A, p, ep, nz, simple⟩ := CentralEnd.exists_simple_transported_quotient a E
  exact CentralEnd.morita_of_simple_quotient a E p nz

/-- Two finite tensor categories are categorically Morita equivalent
if and only if their Drinfeld centers are linearly braided equivalent. -/
theorem finiteMoritaEquivalent_iff_equivalentCenters :
    AreCategoricallyMoritaEquivalent.{max u v,v} k C B ↔ HaveEquivalentCenters k C B := by
  refine ⟨AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor, fun h => ?_⟩
  obtain ⟨E⟩ := h.nonempty_linearBraidedEquivalence
  exact E.symm.moritaOfFiniteCenters

end CatLib
