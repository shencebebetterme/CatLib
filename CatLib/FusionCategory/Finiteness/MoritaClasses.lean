/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:56:14 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleRestriction
public import CatLib.FusionCategory.BimoduleMorita
public import CatLib.FusionCategory.MoritaAlgebraPresentation
public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.TensorCategory.Module.MoritaRestrictAlong

/-! # The Morita class as the image of module categories

A module category has a fusion dual in the original object universe,
by reconstruction and Eilenberg–Watts. We form its tensor equivalence
class. This surjects onto the set of Morita partners and is unchanged
by precomposition of the module action with a tensor autoequivalence.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory ModuleInternalHom
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

universe u
variable (k : Type) [Field k]

/-- Linear monoidal equivalence of fusion categories. -/
def FusionModel.tensorSetoid : Setoid (FusionModel.{u,0,0} k) where
  r P Q := ∃ E : P.carrier ≌ Q.carrier, E.functor.Linear k ∧ Nonempty E.functor.Monoidal
  iseqv := by
    constructor
    · intro P
      exact ⟨CategoryTheory.Equivalence.refl,
        inferInstanceAs ((𝟭 P.carrier).Linear k), ⟨inferInstanceAs (𝟭 P.carrier).Monoidal⟩⟩
    · rintro P Q ⟨E,lin,⟨mon⟩⟩
      let := E.inverseMonoidal
      exact ⟨E.symm, inferInstanceAs (E.inverse.Linear k), ⟨inferInstance⟩⟩
    · rintro P Q S ⟨E,lin,⟨mon⟩⟩ ⟨F,lin',⟨mon'⟩⟩
      exact ⟨E.trans F, inferInstanceAs ((E.functor ⋙ F.functor).Linear k), ⟨inferInstance⟩⟩

abbrev TensorClass := Quotient (FusionModel.tensorSetoid.{u} k)

variable {k}

abbrev FusionModel.tensorClass (P : FusionModel.{u,0,0} k) : TensorClass.{u} k :=
  Quotient.mk _ P

theorem FusionModel.tensorClass_eq {P Q : FusionModel.{u,0,0} k} :
    P.tensorClass = Q.tensorClass ↔
    ∃ E : P.carrier ≌ Q.carrier, E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  Quotient.eq

variable [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{0} C] [FusionCategory k C]
variable (k C) in
/-- The set of tensor equivalence classes admitting a categorical Morita
witness over `C`. -/
def moritaClass : Set (TensorClass.{u} k) :=
  {x | ∃ D : FusionModel.{u,0,0} k,
    D.tensorClass = x ∧ AreCategoricallyMoritaEquivalent.{u,0} k C D.carrier}

theorem AreCategoricallyMoritaEquivalent.moritaClass_eq
    {D : Type u} [Category.{0} D] [FusionCategory k D]
    (h : AreCategoricallyMoritaEquivalent.{u,0} k C D) :
    moritaClass k C = moritaClass k D := by
  ext x
  exact ⟨fun ⟨B,e,b⟩ => ⟨B,e,h.symm.trans b⟩, fun ⟨B,e,b⟩ => ⟨B,e,h.trans b⟩⟩

namespace SemisimpleModuleModel
section Partner
universe v w
variable {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]
  {B : Type u} [Category.{w} B] [FusionCategory K B]
variable (M : SemisimpleModuleModel.{v} K B)

/-- Reconstruct a model for the dual with the same universe bounds as the
acting category. -/
theorem exists_partner :
    ∃ D : FusionModel.{max u w,w,w} K,
      Nonempty (MoritaDualEquivalence (C := B) (D := D.carrier) K M.carrier) := by
  let m := Classical.choice M.nonzero
  let h (x : M.carrier) := fusionWitness (C := B) K m.rep x
  let A := endAlgebra (h m.rep)
  have sep := separable_endAlgebra K h M.semisimple
  have conn := CanonicalAlgebra.connected_internalEnd K (h m.rep)
  let irr := RightModules.indecomposable_of_separable_of_finrank_one K A.X sep conn
  let E := reconstructionFromSimple M.semisimple M.indecomposable m h
  have : Nonempty (SimpleClass (RightModules A.X)) :=
    ⟨SimpleClass.mapEquivalence E.toFunctor m⟩
  let : E.inverse.toFunctor.Linear K := ModuleFunctor.linearOfAction K E.inverse.toModuleFunctor
  let := bimoduleFusion K A sep irr
  exact ⟨⟨Bimod A A⟩, ⟨(bimoduleMoritaDual K A sep irr).transport E.inverse⟩⟩

/-- A specific representative of the tensor equivalence class of the dual. -/
def partner : FusionModel.{max u w,w,w} K := M.exists_partner.choose

def comparison : MoritaDualEquivalence (C := B) (D := M.partner.carrier) K M.carrier :=
  M.exists_partner.choose_spec.some

end Partner

variable (M : SemisimpleModuleModel.{u} k C)

theorem partner_morita : AreCategoricallyMoritaEquivalent.{u,0} k C M.partner.carrier :=
  ⟨M.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ _ => projective_of_semisimple M.semisimple _, ⟨M.comparison⟩⟩

variable (k C) in
/-- Passing to the dual is well defined up to tensor equivalence. -/
def dualClass : Quotient (moduleSetoid.{u} k C) → TensorClass.{u} k :=
  Quotient.lift (fun M => M.partner.tensorClass) (by
    rintro M N ⟨E⟩
    let : E.toFunctor.Linear k := ModuleFunctor.linearOfAction k E.toModuleFunctor
    exact FusionModel.tensorClass_eq.mpr ((M.comparison.transport E).equivalentPartner N.comparison))

theorem dualClass_eq {D : FusionModel.{u,0,0} k}
    (e : MoritaDualEquivalence (C := C) (D := D.carrier) k M.carrier) :
    dualClass k C (Quotient.mk _ M) = D.tensorClass :=
  FusionModel.tensorClass_eq.mpr (M.comparison.equivalentPartner e)

variable (k C)

/-- Twisting the action along a tensor autoequivalence leaves the tensor
equivalence class of the dual unchanged. -/
theorem dualClass_restrict (F : C ⥤ C) [F.Monoidal] [F.IsEquivalence] [F.Linear k] [F.Additive]
    (x : Quotient (moduleSetoid.{u} k C)) :
    dualClass k C (restrictPerm k F x) = dualClass k C x := by
  induction x using Quotient.inductionOn with
  | _ N =>
    let q := MoritaDualEquivalence.restrictAlong F N.comparison
    exact (N.restrict F).dualClass_eq (D := N.partner) q

/-- Every tensor equivalence class of Morita partners occurs as a dual. -/
theorem range_dualClass : Set.range (dualClass k C) = moritaClass k C := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    induction y using Quotient.inductionOn with
    | _ N => exact ⟨N.partner, rfl, N.partner_morita⟩
  · rintro ⟨D,rfl,N,cat,ab,lin,act,lm,ex,⟨t⟩⟩
    let : Projective (𝟙_ C) :=
      projective_of_semisimple (IsMultifusionCategory.semisimple (C := C) (k := k)) _
    let ss := ex.semisimple k
    let P : SemisimpleModuleModel.{u} k C :=
      ⟨N,ss,t.nonempty_simples ss,t.indecomposable ss⟩
    exact ⟨Quotient.mk _ P, P.dualClass_eq (D := D) t⟩

theorem finite_moritaClass : (moritaClass k C).Finite := by
  let := finite_classes.{u} k C
  rw [← range_dualClass]
  exact Set.finite_range _

theorem card_moritaClass_le :
    Nat.card (moritaClass k C) ≤ Nat.card (Quotient (moduleSetoid.{u} k C)) := by
  let := finite_classes.{u} k C
  rw [← range_dualClass]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization (dualClass k C))
    Set.rangeFactorization_surjective

end SemisimpleModuleModel
end CatLib
