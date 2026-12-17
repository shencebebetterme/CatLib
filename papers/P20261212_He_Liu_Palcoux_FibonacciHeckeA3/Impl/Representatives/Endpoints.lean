/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Representatives.Induced
public import CatLib.FusionCategory.Morita.RegularOrbit

/-! # Regularity over both Fibonacci factors

The endpoint algebra has unit internal end after restriction to either
factor. Its module category has rank two. Thus the orbit through the
regular module gives a module equivalence with each factor separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits
open Actions
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]

namespace Representatives
section
variable [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
private theorem hom_dimension (S : ClosedSimpleClasses ℂ C) (X Y : S.Category) :
    Module.finrank ℂ (X ⟶ Y) = Module.finrank ℂ (X.obj ⟶ Y.obj) :=
  (LinearEquiv.ofBijective (S.property.ι.mapLinearMap ℂ (X := X) (Y := Y))
    ⟨S.property.ι.map_injective,S.property.ι.map_surjective⟩).finrank_eq

theorem regular_restriction (S E : ClosedSimpleClasses ℂ C)
    (sub : S.property ≤ E.property) (A : Mon E.Category) (sep : IsSeparableAlgebraObject A.X)
    (rank : Nat.card (SimpleClass S.Category) = Nat.card (SimpleClass (RightModules A.X)))
    (obj : ∀ i : SimpleClass C, S.mem i → Module.finrank ℂ (i.rep ⟶ A.X.obj) =
      Module.finrank ℂ (i.rep ⟶ 𝟙_ C)) :
    let := RestrictAction.action (ObjectProperty.ιOfLE sub) (RightModules A.X)
    Nonempty (ModuleEquivalence S.Category (RightModules A.X) S.Category) := by
  let F := ObjectProperty.ιOfLE sub
  let : F.Additive := { map_add := fun {_ _} _ _ => rfl }
  let : F.Linear ℂ := { map_smul := fun {_ _} _ _ => rfl }
  let := RightModules.finiteAbelian ℂ A
  let := RestrictAction.action F (RightModules A.X)
  let (X : S.Category) : Projective X := FusionCategory.projective ℂ _
  let : LinearModuleCategory S.Category (RightModules A.X) ℂ := {
    additive_left X := inferInstanceAs (actionLeft (RightModules A.X) (F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft (RightModules A.X) (F.obj X)).Linear ℂ)
    linear_right m := inferInstanceAs ((F ⋙ actionRight E.Category m).Linear ℂ)
    leftExact_right m := (exact_of_all_projective (F ⋙ actionRight E.Category m)).1
    rightExact_right m := (exact_of_all_projective (F ⋙ actionRight E.Category m)).2 }
  let m := RightModules.regular A.X
  let a (Y : RightModules A.X) := fusionWitness (C := S.Category) ℂ m Y
  let : (actionRight S.Category m).Additive := Functor.additive_of_preserves_binary_products _
  let := SimpleClass.fintype ℂ S.Category
  have ss := IsMultifusionCategory.semisimple (C := S.Category) (k := ℂ)
  refine regular_of_unit_end ℂ (RightModules.semisimple_of_fusion ℂ sep) m a
    ((ss _).isoOfHomDimensions ℂ (ss _) ?_) rank
  intro i
  let v := S.underlyingRepIso i
  exact (actingHomLinearEquiv ℂ (a m) i.rep).finrank_eq.trans
    ((LinearAdjunction.homEquiv ℂ (rightModuleMonad A.X).adj (F.obj i.rep) m).finrank_eq.symm.trans
      ((hom_dimension E (F.obj i.rep) A.X).trans
        ((Linear.homCongr ℂ v.symm (Iso.refl A.X.obj)).finrank_eq.trans
          ((obj _ (S.simpleEquiv i).property).trans
            ((Linear.homCongr ℂ v (Iso.refl (𝟙_ C))).finrank_eq.trans
              (hom_dimension S i.rep (𝟙_ S.Category)).symm)))))

end
end Representatives
variable (H : HeckeRules C)

/-- The module on the commuting endpoint parabolic is regular for each
of the two Fibonacci actions. Both functors act on the same rank-two
category, the right modules over the inducing algebra. -/
def EndpointRepresentative (x : TensorClass.{0} ℂ) : Prop :=
  let := SimpleClass.fintype ℂ C
  ∃ (E : ClosedSimpleClasses ℂ C) (A : Mon E.Category),
    (∀ i, E.mem (H.e i) ↔ i ∈ Pair.ends.labels) ∧ IsSeparableAlgebraObject A.X ∧
    Module.finrank ℂ (𝟙_ E.Category ⟶ A.X) = 1 ∧
    Nat.card (SimpleClass (RightModules A.X)) = 2 ∧
    GoldenRatio.HasMultiplicities H.e Model.r12.profile (E.property.ι.mapMon.obj A).X ∧
    BimoduleRepresentative (E.property.ι.mapMon.obj A) x ∧
    ∀ i : Fin 24, i = 1 ∨ i = 3 →
      ∃ (S : ClosedSimpleClasses ℂ C) (sub : S.property ≤ E.property),
        (∀ j, S.mem (H.e j) ↔ j ∈ ({0,i} : Finset _)) ∧
        let := RestrictAction.action (ObjectProperty.ιOfLE sub) (RightModules A.X)
        Nonempty (ModuleEquivalence S.Category (RightModules A.X) S.Category)

theorem InducedRepresentative.endpoints {x : TensorClass.{0} ℂ}
    (h : InducedRepresentative H .ends 2 .r12 x) : EndpointRepresentative H x := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨E,A,mem,sep,conn,rank,obj,rep⟩ := h
  refine ⟨E,A,mem,sep,conn,rank,obj,rep,?_⟩
  intro i hi
  let T : Finset (Fin 24) := {0,i}
  have closed : ∀ j ∈ T, ∀ k ∈ T, ∀ l, rank24.paths (word k) j l ≠ 0 → l ∈ T := by
    unfold T
    rcases hi with rfl | rfl <;> decide +kernel
  obtain ⟨S,labels⟩ := parabolic_of_labels H.e H.unit H.fusion T (by simp [T]) closed
  have incl : T ⊆ Pair.ends.labels := by
    unfold T
    rcases hi with rfl | rfl <;> decide
  have sub : S.property ≤ E.property := by
    intro X hX j supp
    obtain ⟨l,rfl⟩ := H.e.surjective j
    exact (mem _).mpr (incl ((labels _).mp (hX _ supp)))
  refine ⟨S,sub,labels,Representatives.regular_restriction S E sub A sep ?_ ?_⟩
  · have two : T.card = 2 := by unfold T; rcases hi with rfl | rfl <;> decide
    exact (Nat.card_congr S.simpleEquiv).trans ((Nat.card_congr
      (H.e.subtypeEquiv fun j => (labels j).symm).symm).trans
        (Nat.card_eq_fintype_card.trans ((Fintype.card_coe T).trans (two.trans rank.symm))))
  intro j hj
  obtain ⟨l,rfl⟩ := H.e.surjective j
  have prof : ∀ k ∈ T, Model.r12.profile k = if k = 0 then 1 else 0 := by
    unfold T
    rcases hi with rfl | rfl <;> decide +kernel
  let u : (H.e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep H.unit) ≪≫ fusionUnitClassRepIso ℂ
  refine (obj l).trans ((prof l ((labels _).mp hj)).trans ?_)
  rw [← (Linear.homCongr ℂ (Iso.refl (H.e l).rep) u).finrank_eq, simpleClass_hom_finrank]
  simp

end CatLib.MoritaClassification
