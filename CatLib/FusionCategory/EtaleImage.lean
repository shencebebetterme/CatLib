/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:28:21 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.TensorCategory.Module.SeparableReflection

/-! # Connected étale algebras in the image of a tensor embedding

Full faithfulness lets us recover the algebra structure on every object
in the essential image. In particular, a condition on carriers alone gives
an order isomorphism of connected étale algebra classes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]

/-- A fully faithful linear braided functor reflects connected étaleness. -/
theorem IsConnectedEtaleAlgebraObject.of_map [MonoidalCategory C] [MonoidalCategory D]
    [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (ff : F.FullyFaithful) {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k (F.obj A)) :
    IsConnectedEtaleAlgebraObject k A :=
  ⟨a.1.of_map F ff, (tensorUnitHomEquiv (k := k) F ff A).finrank_eq.trans a.2⟩

namespace CondensableAlgebraClass

variable [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)

/-- The essential-image test for connected étale algebras only involves
their carriers. No algebraic closure assumption on the ground field is needed. -/
theorem mapEmbedding_range_iff {A : D} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    of a ∈ Set.range (mapEmbedding F ff) ↔ F.essImage A := by
  let := ff.full
  let := ff.faithful
  rw [← Functor.essImage_mapMon (F := F) (M := Mon.mk A)]
  constructor
  · rintro ⟨x,hx⟩
    induction x using Quotient.inductionOn with
    | h B =>
      have b : IsConnectedEtaleAlgebraObject k B.obj.X := B.property
      exact ⟨B.obj,(of_eq_of_iff (b.map F ff) a).mp hx⟩
  · rintro ⟨M,⟨e⟩⟩
    let := F.monObjObj M.X
    have m : IsConnectedEtaleAlgebraObject k (F.obj M.X) := by
      let j : A ≅ F.obj M.X := (Mon.forget D).mapIso e.symm
      have : IsMonHom j.hom := e.inv.isMonHom_hom
      exact a.of_iso j
    exact ⟨of (m.of_map F ff), (of_eq_of_iff _ a).mpr ⟨e⟩⟩

variable (h : ∀ (A : D) [MonObj A], IsConnectedEtaleAlgebraObject k A → F.essImage A)

/-- A fully faithful braided functor classifies connected étale algebras as soon
as every carrier lies in its essential image. -/
def orderIsoOfEssImage :
    CondensableAlgebraClass k C ≃o CondensableAlgebraClass k D :=
  OrderIso.ofSurjective (mapEmbedding F ff) (by
    intro x
    induction x using Quotient.inductionOn with
    | h A => exact (mapEmbedding_range_iff F ff A.property).mpr (h _ A.property))

@[simp] theorem orderIsoOfEssImage_of {A : C} [MonObj A] (a : IsConnectedEtaleAlgebraObject k A) :
    orderIsoOfEssImage F ff h (of a) = of (a.map F ff) := rfl

@[simp] theorem fpDim_orderIsoOfEssImage [IsAlgClosed k] (x : CondensableAlgebraClass k C) :
    fpDim (orderIsoOfEssImage F ff h x) = fpDim x :=
  fpDim_mapEmbedding F ff x

/-- Under the same carrier condition, the map on algebras is an equivalence
of categories. This retains all algebra maps, including automorphisms. -/
def equivalenceOfEssImage :
    (condensableAlgebras k C).FullSubcategory ≌ (condensableAlgebras k D).FullSubcategory := by
  let M := mapFunctor (k := k) F ff
  let full : M.FullyFaithful := Functor.FullyFaithful.ofCompFaithful
    (G := (condensableAlgebras k D).ι)
    ((condensableAlgebras k C).fullyFaithfulι.comp ff.mapMon)
  let := full.full
  let := full.faithful
  let : M.EssSurj := ⟨fun A => by
    obtain ⟨x,hx⟩ := (orderIsoOfEssImage F ff h).surjective (ThinSkeleton.mk A)
    induction x using Quotient.inductionOn with
    | h B =>
      change orderIsoOfEssImage F ff h (of B.property) = _ at hx
      rw [orderIsoOfEssImage_of] at hx
      exact ⟨B,Quotient.exact hx⟩⟩
  let : M.IsEquivalence := {}
  exact M.asEquivalence

/-- Essential surjectivity on connected étale carriers is both necessary
and sufficient for the induced functor on algebras to be an equivalence. -/
theorem mapFunctor_isEquivalence_iff :
    (mapFunctor (k := k) F ff).IsEquivalence ↔
      ∀ (A : D) [MonObj A], IsConnectedEtaleAlgebraObject k A → F.essImage A := by
  refine ⟨?_, fun p => (equivalenceOfEssImage F ff p).isEquivalence_functor⟩
  intro e A m a
  let M := mapFunctor (k := k) F ff
  let N : (condensableAlgebras k D).FullSubcategory := ⟨Mon.mk A,a⟩
  let U := (condensableAlgebras k D).ι ⋙ Mon.forget D
  exact ⟨(M.objPreimage N).obj.X, ⟨U.mapIso (M.objObjPreimageIso N)⟩⟩

end CondensableAlgebraClass
end CatLib
