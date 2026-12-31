/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ComplexFractions
public import CatLib.FusionCategory.Frobenius.PivotPencils
public import CatLib.FusionCategory.Frobenius.GenericCircles

/-! # Evaluation of pivot ratios on the function field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed Mixed.Loops Filter
variable {Z N : Type} [TopologicalSpace Z] [Field N] [Algebra ℂ N]
    {q : C(Z,Space n)} {j : functions q →+* N} {z : Fin n → N}
    {b : Fin (n+1) → Form n}


def ratioAt (q : C(Z,Space n)) (b : Fin (n+1) → Form n) (i : Fin n) : functions q :=
  ⟨_,sub_functions q (every (formUnits q) _ (b i.castSucc) (b i.succ))⟩

theorem ratioAt_mul (q : C(Z,Space n)) (b : Fin (n+1) → Form n) (i : Fin n) :
    (ratioAt q b i).val * form (variableAt q) (b i.succ) = form (variableAt q) (b i.castSucc) :=
  congrArg Units.val (div_mul_cancel (formUnits q (b i.castSucc)) (formUnits q (b i.succ)))

theorem ratioAt_apply (q : C(Z,Space n)) (b : Fin (n+1) → Form n) (i : Fin n) (a : Z) :
    (ratioAt q b i).val a = ratios b (q a).val i := by
  have e := DFunLike.congr_fun (ratioAt_mul q b i) a
  rw [ContinuousMap.mul_apply,form_value,form_value] at e
  exact (eq_div_iff (nonzero _ _)).mpr e

def ratioRing (q : C(Z,Space n)) (b : Fin (n+1) → Form n) :
    MvPolynomial (Fin n) ℂ →+* functions q :=
  let _ := functionConstants q
  eval₂Hom (algebraMap ℂ _) (ratioAt q b)

theorem ratioRing_C (q : C(Z,Space n)) (b : Fin (n+1) → Form n) (a : ℂ) :
    (ratioRing q b (C a)).val = ContinuousMap.const Z a := by
  rw [ratioRing,eval₂Hom_C]
  rfl

theorem ratioRing_X (q : C(Z,Space n)) (b : Fin (n+1) → Form n) (i : Fin n) :
    ratioRing q b (X i) = ratioAt q b i := eval₂Hom_X' _ _ _

theorem ratioRing_apply (q : C(Z,Space n)) (b : Fin (n+1) → Form n)
    (P : MvPolynomial (Fin n) ℂ) (a : Z) :
    (ratioRing q b P).val a = eval (ratios b (q a).val) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [ratioRing_C,eval_C]; rfl
  | add u v h t => rw [map_add,map_add,Subring.coe_add,ContinuousMap.add_apply,h,t]
  | mul_X u i h =>
    rw [map_mul,map_mul,Subring.coe_mul,ContinuousMap.mul_apply,h,ratioRing_X,ratioAt_apply,eval_X]

namespace CoordinateField
variable [Nonempty Z] (H : CoordinateField j z) (hn : 0 < n) (sur : Surjective q)
include H hn sur

theorem ratio (b : Fin (n+1) → Form n) (i : Fin n) : j (ratioAt q b i) = ratios b z i := by
  let x (t) : functions q :=
    ⟨_,sub_functions q ((coordinates q hn sur).le (poly_coord _ _ t))⟩
  have e : ratioAt q b i * form x (b i.succ) = form x (b i.castSucc) := by
    apply Subtype.ext
    rw [Subring.coe_mul]
    change _ * (functions q).subtype _ = (functions q).subtype _
    rw [form_map,form_map]
    exact ratioAt_mul q b i
  have h := congrArg j e
  rw [map_mul,form_map,form_map,show j ∘ x = z from funext (fun t => H.vars t _ rfl)] at h
  exact (eq_div_iff (detect (H.independent hn sur) (Nat.cast_ne_zero.mpr hn.ne') _)).mpr h

theorem ratios_eval (b : Fin (n+1) → Form n) (P : MvPolynomial (Fin n) ℂ) :
    j (ratioRing q b P) = aeval (ratios b z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact H.constant c _ (ratioRing_C q b c)
  | add u v a t => rw [map_add,map_add,map_add,a,t]
  | mul_X u i a => rw [map_mul,map_mul,map_mul,a,ratioRing_X,aeval_X,H.ratio hn sur]

theorem directions (s : Spanning b) [Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (range z)) N] :
    ∃ U : Ultrafilter (Space n), Generic (U : Filter (Space n)) (fun a => ratios b a.val) := by
  apply generic_exists
  intro P ne
  by_contra! h
  have v : ratioRing q b P = 0 :=
    Subtype.ext (ContinuousMap.ext (fun a => (ratioRing_apply q b P a).trans (h (q a))))
  apply ne
  have ind := s.independent (H.independent hn sur) (Nat.cast_ne_zero.mpr hn.ne')
  exact ind (by rw [← H.ratios_eval hn sur,v,map_zero,map_zero])

end CoordinateField

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
