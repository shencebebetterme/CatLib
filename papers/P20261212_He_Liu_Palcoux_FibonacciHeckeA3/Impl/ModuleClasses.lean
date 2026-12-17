/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MinimumAlgebra
public import CatLib.FusionCategory.Finiteness.ModuleCategories
public import CatLib.FusionCategory.MoritaWitness

/-! # Module equivalence classes and the fibers of Theorem 6.1

We count elements of the quotient of CatLib's semisimple module models
by genuine module equivalence. The map to triples is intrinsic once the
three Hecke generators have been marked. Its fibers measure the possible
categorifications of one action on simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification

open CategoryTheory MonoidalCategory MonoidalLeftAction Actions
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
universe u

/-- The marked Hecke fusion rules. The data specify the action on the
regular category only. -/
structure HeckeRules (C : Type u) [Category.{0} C] [FusionCategory ℂ C] where
  e : Fin 24 ≃ SimpleClass C
  unit : e 0 = fusionUnitClass ℂ
  sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep
  fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j

/-- Nonzero indecomposable finite semisimple module categories up to
module equivalence, in the same object universe as the source. -/
abbrev ModuleClass (C : Type u) [Category.{0} C] [FusionCategory ℂ C] :=
  Quotient (SemisimpleModuleModel.moduleSetoid.{u} ℂ C)

variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]

abbrev moduleClass (M : SemisimpleModuleModel.{u} ℂ C) : ModuleClass C :=
  Quotient.mk _ M

theorem moduleClass_eq {M N : SemisimpleModuleModel.{u} ℂ C} :
    moduleClass M = moduleClass N ↔ Nonempty (ModuleEquivalence C M.carrier N.carrier) :=
  Quotient.eq

/-- Rank is independent of the representative. -/
def moduleClassRank : ModuleClass C → ℕ :=
  Quotient.lift (fun M => Nat.card (SimpleClass M.carrier)) (by
    rintro M N ⟨E⟩
    exact Nat.card_congr (SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence))

theorem finite_model (M : SemisimpleModuleModel.{u} ℂ C) : FiniteAbelianCategory ℂ M.carrier := by
  let (m : M.carrier) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := M.nonzero
  let := FiniteAbelianCategory.finite_simples (C := C) (k := ℂ)
  let := M.indecomposable.finite_simples M.semisimple (IsMultifusionCategory.semisimple (k := ℂ))
  exact FiniteAbelianCategory.ofSemisimple ℂ M.carrier M.semisimple

namespace HeckeRules
variable (H : HeckeRules C)

/-- The three action matrices of `M` agree with the triple of `r`. -/
def Lifts (M : SemisimpleModuleModel.{u} ℂ C) (r : Model) : Prop :=
  ∃ f : Fin r.rank ≃ SimpleClass M.carrier, ∀ c i j,
    moduleActionMatrix ℂ (H.e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ)

theorem existsUnique_lift (M : SemisimpleModuleModel.{u} ℂ C) : ∃! r, H.Lifts M r := by
  let := finite_model M
  let := M.nonzero
  let := SimpleClass.fintype ℂ M.carrier
  exact theorem6_1 ℂ H.e H.unit H.sd H.fusion M.semisimple M.indecomposable

theorem lifts_transport {M N : SemisimpleModuleModel.{u} ℂ C} {r : Model}
    (E : ModuleEquivalence C M.carrier N.carrier) (h : H.Lifts M r) : H.Lifts N r := by
  let : E.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : E.toFunctor.Linear ℂ := ModuleFunctor.linearOfAction ℂ E.toModuleFunctor
  obtain ⟨f, hf⟩ := h
  refine ⟨f.trans (SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence), fun c i j => ?_⟩
  exact (ModuleEquivalence.moduleActionMatrix_map ℂ E (H.e (generator c)).rep
    (f j) (f i)).trans (hf c i j)

/-- The action triple of a module category, independent of the representative. -/
def actionRow : ModuleClass C → Model :=
  Quotient.lift (fun M => (H.existsUnique_lift M).exists.choose) (by
    rintro M N ⟨E⟩
    exact (H.existsUnique_lift N).unique
      (H.lifts_transport E (H.existsUnique_lift M).exists.choose_spec)
      (H.existsUnique_lift N).exists.choose_spec)

theorem actionRow_iff (M : SemisimpleModuleModel.{u} ℂ C) (r : Model) :
    H.actionRow (moduleClass M) = r ↔ H.Lifts M r := by
  have h : H.Lifts M (H.actionRow (moduleClass M)) :=
    (H.existsUnique_lift M).exists.choose_spec
  exact ⟨fun eq => eq ▸ h, fun a => (H.existsUnique_lift M).unique h a⟩

theorem actionRow_rank (x : ModuleClass C) : (H.actionRow x).rank = moduleClassRank x := by
  induction x using Quotient.inductionOn with
  | _ M =>
    obtain ⟨f, _⟩ := (H.actionRow_iff M _).mp rfl
    exact (Nat.card_fin _).symm.trans (Nat.card_congr f)

/-- Classes in one fiber of the forgetful map to labeled triples. -/
abbrev Fiber (r : Model) := {x : ModuleClass C // H.actionRow x = r}

theorem nonempty_fiber_iff (r : Model) : Nonempty (H.Fiber r) ↔ r.HasLift H.e := by
  constructor
  · rintro ⟨⟨x,h⟩⟩
    induction x using Quotient.inductionOn with
    | _ M =>
      exact ⟨M.carrier, inferInstance, inferInstance, inferInstance, finite_model M,
        inferInstance, inferInstance, M.semisimple, M.indecomposable, (H.actionRow_iff M r).mp h⟩
  · rintro ⟨P,cat,ab,lin,fin,act,lm,ss,irr,f,hf⟩
    have h : Nonempty (SimpleClass P) := ⟨f r.root⟩
    let M : SemisimpleModuleModel.{u} ℂ C := ⟨P,ss,h,irr⟩
    exact ⟨⟨moduleClass M, (H.actionRow_iff M _).mpr ⟨f,hf⟩⟩⟩

theorem fiber_algebra_iff (r : Model) :
    Nonempty (H.Fiber r) ↔ GoldenRatio.HasAlgebra H.e r.profile :=
  (H.nonempty_fiber_iff r).trans (r.hasLift_iff H.e H.unit H.sd H.fusion)

theorem subsingleton_fiber (r : Model)
    (unique : ∀ M N : SemisimpleModuleModel.{u} ℂ C, H.Lifts M r → H.Lifts N r →
      Nonempty (ModuleEquivalence C M.carrier N.carrier)) : Subsingleton (H.Fiber r) := by
  constructor
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  apply Subtype.ext
  change x = y
  induction x using Quotient.inductionOn with
  | _ M =>
    induction y using Quotient.inductionOn with
    | _ N =>
      exact moduleClass_eq.mpr (unique M N ((H.actionRow_iff M _).mp hx)
        ((H.actionRow_iff N _).mp hy))

theorem Lifts.card {H : HeckeRules C} {M : SemisimpleModuleModel.{u} ℂ C}
    {r : Model} (h : H.Lifts M r) [Fintype (SimpleClass M.carrier)] :
    Fintype.card (SimpleClass M.carrier) = r.rank := by
  obtain ⟨f,_⟩ := h
  exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)

theorem unique_twelve : Subsingleton (H.Fiber .r12) := by
  apply H.subsingleton_fiber
  intro M N hm hn
  let := finite_model M
  let := finite_model N
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  exact equivalent_of_rank_twelve H.e H.unit H.sd H.fusion M.semisimple M.indecomposable
    N.semisimple N.indecomposable hm.card hn.card

theorem unique_regular : Subsingleton (H.Fiber .r24) := by
  apply H.subsingleton_fiber
  intro M N hm hn
  let := finite_model M
  let := finite_model N
  let := SimpleClass.fintype ℂ M.carrier
  let := SimpleClass.fintype ℂ N.carrier
  exact equivalent_of_rank_twenty_four H.e H.unit H.sd H.fusion M.semisimple M.indecomposable
    N.semisimple N.indecomposable hm.card hn.card

theorem count_regular : Nat.card (H.Fiber .r24) = 1 := by
  let := H.unique_regular
  let := (H.nonempty_fiber_iff .r24).mpr (hasLift_twenty_four H.e H.unit H.sd H.fusion)
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

end HeckeRules
end CatLib.MoritaClassification
