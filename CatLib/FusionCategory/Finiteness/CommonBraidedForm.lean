/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:29:02 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.CountableForm
public import CatLib.CategoryTheory.Linear.BraidedGenerators
public import CatLib.FusionCategory.Finiteness.ExtendedFusion

/-! # A common braided form for a category and its complex realization

The comparison functors are faithful, essentially surjective and
semilinear. The common objects include specified preimages of every
simple class. Thus one can compare identities of morphisms before and
after extension, including identities involving the crossing itself.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Semisimple
open scoped Classical ScalarExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- A comparison functor from a common field of definition. -/
structure BraidedBaseChange (K : Type) (k : Type*) [Field K] [Field k]
    (B : Type 1) (C : Type*) [Category.{0} B] [Category* C]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] where
  field : K →+* k
  F : B ⥤ C
  [additive : F.Additive]
  [braided : F.Braided]
  [faithful : F.Faithful]
  [essSurj : F.EssSurj]
  map_smul {X Y : B} (a : K) (f : X ⟶ Y) : F.map (a • f) = field a • F.map f
  finrank (X Y : B) : Module.finrank K (X ⟶ Y) = Module.finrank k (F.obj X ⟶ F.obj Y)

attribute [instance] BraidedBaseChange.additive BraidedBaseChange.braided
  BraidedBaseChange.faithful BraidedBaseChange.essSurj

/-- A common form with a bijection of simples and chosen lifts of
simple representatives to the middle category. -/
structure CommonBraidedForm (k : Type*) (l : Type) [Field k] [Field l]
    (C : Type*) (D : Type 1) [Category* C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D] where
  K : Type
  [field : Field K]
  [zero : CharZero K]
  [closed : IsAlgClosed K]
  B : Type 1
  [category : Category.{0} B]
  [fusion : BraidedFusionCategory K B]
  left : BraidedBaseChange K k B C
  right : BraidedBaseChange K l B D
  labels : SimpleClass C ≃ SimpleClass D
  lift : SimpleClass C → B
  leftIso (i : SimpleClass C) : i.rep ≅ left.F.obj (lift i)
  rightIso (i) : (labels i).rep ≅ right.F.obj (lift i)

attribute [instance] CommonBraidedForm.field CommonBraidedForm.zero CommonBraidedForm.closed
  CommonBraidedForm.category CommonBraidedForm.fusion

section Complex
variable {k : Type*} {K : Type} [Field k] [Field K] [CharZero K] [IsAlgClosed K] [Algebra K ℂ]
    {B : Type 1} {C : Type*} [Category.{0} B] [Category* C]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C]

open DeligneTensorProduct

private theorem complex_of_base (a : BraidedBaseChange K k B C)
    (e : SimpleClass C ≃ SimpleClass B) (t : ∀ i, i.rep ≅ a.F.obj (e i).rep) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (CommonBraidedForm k ℂ C D) := by
  let f := labelEquiv K B
  let d : SchurGenerators K (simpleLabels.{0} B) B :=
    SchurGenerators.ofFullyFaithful K (𝟭 B) (Functor.FullyFaithful.ofFullyFaithful _)
      (fun i => (f i).rep) f (fun _ => Iso.refl _) (split_of_isAlgClosed B K)
      (IsMultifusionCategory.semisimple (k := K))
  let := ScalarExtension.fusion ℂ d
  let := BraidedFusionCategory.ofExisting ℂ (ScalarExtension K ℂ B)
  let b : BraidedBaseChange K ℂ B (ScalarExtension K ℂ B) :=
    { field := algebraMap K ℂ, F := ScalarExtension.of K ℂ B
      map_smul := ScalarExtension.of_smul K ℂ B
      finrank := fun X Y => (ScalarExtension.finrank (K := K) ℂ X Y).symm }
  exact ⟨ScalarExtension K ℂ B,inferInstance,inferInstance,⟨{
    K := K, B := B, left := a, right := b
    labels := e.trans (f.symm.trans (ScalarExtension.simpleEquiv ℂ d))
    lift := fun i => (e i).rep
    leftIso := t
    rightIso := fun i => ScalarExtension.repIso ℂ d (f.symm (e i)) ≪≫
      b.F.mapIso (eqToIso (congrArg SimpleClass.rep (f.apply_symm_apply (e i)))) }⟩⟩

end Complex

universe u

/-- Every braided fusion category in characteristic zero has a complex
model preserving its full set of simple objects and its braiding. The
field of definition is countable, even for a large original field. -/
theorem BraidedFusionCategory.exists_complex_form (k : Type u) [Field k] [CharZero k]
    [IsAlgClosed k] (C : Type*) [Category* C] [BraidedFusionCategory k C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (CommonBraidedForm k ℂ C D) := by
  obtain ⟨M,_,_,e,_,⟨_⟩⟩ := FusionCategory.exists_standard_model k C
  let := Functor.additive_of_preserves_binary_products e.functor
  let : e.inverse.Monoidal := e.inverseMonoidal
  let : e.inverse.Linear k := Equivalence.inverseLinear (R := k) e
  let := BraidedCategory.ofFullyFaithful e.inverse
  let := TensorGenerators.pullBraided e.inverse
  let := BraidedFusionCategory.ofExisting k M
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k M
  obtain ⟨S,h⟩ := P.eventually_braidedOver.exists
  let K := fieldOfEntries S
  obtain ⟨L,_,_,_,⟨f⟩⟩ := FusionCategory.exists_small_fieldEquiv K
  obtain ⟨ι⟩ := exists_complex_ringHom_of_countable K
  let := (ι.comp f.toRingHom).toAlgebra
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let := (Framed.scalarExtension K M).essSurj
  let j := Framed.forget K M
  let bj : j.Braided := {
    braided := fun X Y => by
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  obtain ⟨a,iso⟩ := h.toDefinedOver.exists_labelIso
  let := FusionCategory.reindexField K (Framed K M) f
  let : BraidedCategory (Framed K M) := h.braided
  obtain ⟨B,_,_,g,_,⟨_⟩⟩ := FusionCategory.exists_standard_model L (Framed K M)
  let := Functor.additive_of_preserves_binary_products g.functor
  let : g.inverse.Monoidal := g.inverseMonoidal
  let : g.inverse.Linear L := Equivalence.inverseLinear (R := L) g
  let := BraidedCategory.ofFullyFaithful g.inverse
  let := TensorGenerators.pullBraided g.inverse
  let := BraidedFusionCategory.ofExisting L B
  let b : BraidedBaseChange L k B C := {
    field := (algebraMap K k).comp f.toRingHom
    F := g.inverse ⋙ j ⋙ e.inverse
    map_smul := by
      intro X Y r m
      simp only [Functor.comp_map,Functor.map_smul]
      exact e.inverse.map_smul ((algebraMap K k) (f r)) _
    finrank := by
      intro X Y
      exact (LinearEquiv.ofBijective (g.inverse.mapLinearMap L)
        (g.fullyFaithfulInverse.map_bijective X Y)).finrank_eq.trans
        ((FusionCategory.finrank_reindexField f _ _).trans ((Framed.finrank _ _).trans
          (LinearEquiv.ofBijective (e.inverse.mapLinearMap k)
            (e.fullyFaithfulInverse.map_bijective _ _)).finrank_eq)) }
  let m := SimpleClass.equivOfEquivalence e
  apply complex_of_base b (m.trans (a.trans (SimpleClass.equivOfEquivalence g)))
  intro i
  let u := (SimpleClass.mapRepIso g.functor (a (m i)))
  let v := g.inverse.mapIso u ≪≫ (g.unitIso.app _).symm ≪≫ (iso (m i)).some
  exact e.unitIso.app _ ≪≫ e.inverse.mapIso ((SimpleClass.mapRepIso e.functor i).symm ≪≫
    (j.mapIso v).symm)

end CatLib
