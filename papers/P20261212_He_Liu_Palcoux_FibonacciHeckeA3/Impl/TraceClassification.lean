/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:15:20 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.MoritaClass

/-! # One integer distinguishes the seven Morita partners

The ordinary fusion-coefficient pairing descends to tensor classes.
The row bijection of Theorem 1.1 identifies it with the restriction
of the nine vacuum trace values to the seven realized rows.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory SemisimpleModuleModel FusionCenter.Restriction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- The pairing trace of any representative of a tensor class. -/
def classTrace : TensorClass.{0} ℂ → ℕ :=
  Quotient.lift (fun D => let := SimpleClass.fintype ℂ D.carrier; pairingTrace D.carrier) (by
    rintro D E ⟨F,lin,⟨mon⟩⟩
    let := SimpleClass.fintype ℂ D.carrier
    let := SimpleClass.fintype ℂ E.carrier
    let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
    apply pairingTrace_invariant (SimpleClass.equivOfEquivalence F)
    intro i j k
    let a := SimpleClass.mapRepIso F.functor
    exact ((fusionMultiplicity_congr ℂ (a i) (a j) (a k)).trans
      (fusionMultiplicity_map ℂ F.functor i.rep j.rep k.rep)).symm)

theorem classTrace_eq (D : FusionModel.{0,0,0} ℂ) [s : Fintype (SimpleClass D.carrier)] :
    classTrace D.tensorClass = pairingTrace D.carrier := by
  cases Subsingleton.elim s (SimpleClass.fintype ℂ D.carrier)
  rfl

/-- The seven traces in increasing order of the Hecke module rank. -/
def Row.traceValue : Row → ℕ
  | .r2 => 1093
  | .r4 => 1114
  | .r8 => 1133
  | .r10 => 1154
  | .r12 => 1175
  | .r16 => 1194
  | .r24 => 1255

theorem Row.traceValue_injective : Function.Injective Row.traceValue :=
  show ∀ ⦃r s⦄, Row.traceValue r = Row.traceValue s → r = s by decide

/-- An enumeration of tensor classes by the seven distinct integers. -/
def TraceClassification (S : Set (TensorClass.{0} ℂ)) : Prop :=
  ∃ e : Row ≃ ↥S, ∀ r, classTrace (e r).val = r.traceValue

variable {S : Set (TensorClass.{0} ℂ)} {D E : FusionModel.{0,0,0} ℂ}

theorem TraceClassification.injective (c : TraceClassification S) : Set.InjOn classTrace S := by
  obtain ⟨e,t⟩ := c
  intro x hx y hy eq
  obtain ⟨r,hr⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨s,hs⟩ := e.surjective ⟨y,hy⟩
  have g : r = s := Row.traceValue_injective (by rw [← t, ← t, hr, hs]; exact eq)
  exact congrArg Subtype.val (hr.symm.trans (g ▸ hs))

theorem TraceClassification.values (c : TraceClassification S) :
    classTrace '' S = {1093,1114,1133,1154,1175,1194,1255} := by
  obtain ⟨e,t⟩ := c
  have values : Finset.univ.image Row.traceValue = {1093,1114,1133,1154,1175,1194,1255} :=
    by decide +kernel
  rw [Set.image_eq_range, ← e.surjective.range_comp (fun x : S => classTrace x.val)]
  change Set.range (fun r => classTrace (e r).val) = _
  rw [funext t, ← Fintype.coe_image_univ, values]
  simp

theorem TraceClassification.pairingTrace_iff (c : TraceClassification S)
    [Fintype (SimpleClass D.carrier)] [Fintype (SimpleClass E.carrier)]
    (d : D.tensorClass ∈ S) (e : E.tensorClass ∈ S) :
    pairingTrace D.carrier = pairingTrace E.carrier ↔
      ∃ F : D.carrier ≌ E.carrier, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal := by
  rw [← classTrace_eq D, ← classTrace_eq E, ← FusionModel.tensorClass_eq]
  exact ⟨c.injective d e, congrArg classTrace⟩

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]

/-- A fixed vector with parameters `a,c` has trace `1255 - 61a - 40c`.
The sum form avoids subtraction in the natural numbers. -/
theorem HeckeCenter.trace_parameters (i : Fin 9) :
    HeckeCenter.traceValue i + 61 * (parameters i).1 + 40 * (parameters i).2 = 1255 := by
  revert i
  decide +kernel

/-- On the dual of a module, the trace can be read from the module rank. -/
theorem HeckeCenter.trace_dual (h : HeckeCenter C) (H : HeckeRules C)
    (x : ModuleClass C) (r : Row) (hr : r.moduleRank = moduleClassRank x) :
    classTrace (dualClass ℂ C x) = r.traceValue := by
  induction x using Quotient.inductionOn with
  | _ M =>
    let := SimpleClass.fintype ℂ M.partner.carrier
    change classTrace M.partner.tensorClass = _
    have table : ∀ s : Row, ∃ i : Fin 9,
        s.moduleRank = ![2,4,6,8,10,12,16,18,24] i ∧
        HeckeCenter.traceValue i = s.traceValue := by decide +kernel
    obtain ⟨i,rank,val⟩ := table r
    rw [classTrace_eq, ← val]
    exact (h.partner M).pairingTrace_value i
      (h.partner_label H M i (hr.symm.trans (rank.trans (rank_table i).1.symm)))

theorem Classification.traceClassification (a : Classification C)
    (H : HeckeRules C) (h : HeckeCenter C) : TraceClassification (moritaClass ℂ C) := by
  obtain ⟨e,t⟩ := a.rows
  refine ⟨e,fun r => ?_⟩
  have mem : (e r).val ∈ Set.range (dualClass ℂ C) := by
    rw [range_dualClass]
    exact (e r).property
  obtain ⟨x,hx⟩ := mem
  exact (congrArg classTrace hx.symm).trans (h.trace_dual H x r ((t r x).mp hx.symm))

theorem Classification.pairingTrace_iff (a : Classification C)
    (H : HeckeRules C) (h : HeckeCenter C)
    [Fintype (SimpleClass D.carrier)] [Fintype (SimpleClass E.carrier)]
    (d : D.tensorClass ∈ moritaClass ℂ C) (e : E.tensorClass ∈ moritaClass ℂ C) :
    pairingTrace D.carrier = pairingTrace E.carrier ↔
      ∃ F : D.carrier ≌ E.carrier, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal :=
  (a.traceClassification H h).pairingTrace_iff d e

theorem Classification.pairingTrace_values (a : Classification C)
    (H : HeckeRules C) (h : HeckeCenter C) :
    classTrace '' moritaClass ℂ C = {1093,1114,1133,1154,1175,1194,1255} :=
  (a.traceClassification H h).values

open MonoidalCategory
attribute [local instance] endofunctorMonoidalCategory

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [IsIdempotentComplete B]
    {V : Horizontal.Vertex → B} {G : B ⥤ B} [G.Additive] [G.Linear ℂ]
    {g : Connection.Vertical V G Horizontal.edge}
    {L : A.carrier ⥤ B ⥤ B} [L.LaxMonoidal]
    (J : Horizontal.Corner g (fun i => (P.e i).rep) L)
    (positive : IsPseudoUnitary A.carrier)

include J positive

/-- The principal presentation supplies both the Hecke category and its center data. -/
theorem Principal.traceClassification : TraceClassification (moritaClass ℂ A.carrier) := by
  obtain ⟨M,_,⟨H⟩,pu⟩ := P.hecke_dual J positive
  obtain ⟨h⟩ := P.exceptional_center positive
  obtain ⟨a,eq,_⟩ := theorem1_1 P J positive H pu
  rw [eq]
  exact a.traceClassification H (h.partner M)

/-- A single integer computed from the two multiplication tables decides
linear tensor equivalence of arbitrary representatives in the Morita class. -/
theorem Principal.pairingTrace_iff
    [Fintype (SimpleClass D.carrier)] [Fintype (SimpleClass E.carrier)]
    (d : D.tensorClass ∈ moritaClass ℂ A.carrier) (e : E.tensorClass ∈ moritaClass ℂ A.carrier) :
    pairingTrace D.carrier = pairingTrace E.carrier ↔
      ∃ F : D.carrier ≌ E.carrier, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal :=
  (P.traceClassification J positive).pairingTrace_iff d e

/-- Every listed value occurs, and these are all the possible values. -/
theorem Principal.pairingTrace_values :
    classTrace '' moritaClass ℂ A.carrier = {1093,1114,1133,1154,1175,1194,1255} :=
  (P.traceClassification J positive).values

end CatLib.MoritaClassification
