/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:31:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslationTests
public import CatLib.FusionCategory.Frobenius.RefinedField
public import CatLib.FusionCategory.Frobenius.TransversePaths

/-! # The sum and the difference functions on the common cover -/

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

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Filter Mixed Mixed.Loops
open scoped unitInterval
variable {M} {N : Type} [Field N] [Algebra ℂ N] (F : FieldData M N) (i : Fin n)

namespace FieldData

def sumRing : MvPolynomial (Fin n) ℂ →+* functions M.base :=
  let _ := functionConstants M.base
  eval₂Hom (algebraMap ℂ _) (separated i ((M.layerMap F.positive) ∘ P.var))

theorem sumRing_C (a : ℂ) :
    (F.sumRing i (C a)).val = ContinuousMap.const M.Z a := by
  rw [sumRing,eval₂Hom_C]; rfl

theorem sumRing_X (j) :
    F.sumRing i (X j) = separated i ((M.layerMap F.positive) ∘ P.var) j :=
  eval₂Hom_X' _ _ _

theorem sumRing_value (j) (x : M.Z) :
    (F.sumRing i (X j)).val x = separated i (M.base x).val j := by
  rw [sumRing_X]
  exact congrFun (separated_map ((evaluate x).comp (functions M.base).subtype) i _) j

theorem sumRing_eval (q : MvPolynomial (Fin n) ℂ) (x : M.Z) :
    (F.sumRing i q).val x = eval (separated i (M.base x).val) q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [sumRing_C,eval_C]; rfl
  | add u v h t => rw [map_add,map_add,Subring.coe_add,ContinuousMap.add_apply,h,t]
  | mul_X u j h =>
    rw [map_mul,map_mul,Subring.coe_mul,ContinuousMap.mul_apply,h,sumRing_value,eval_X]

theorem sumRing_map (q : MvPolynomial (Fin n) ℂ) :
    F.j (F.sumRing i q) = aeval (separated i F.z) q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact F.coord.constant c _ (F.sumRing_C i c)
  | add u v h t => rw [map_add,map_add,map_add,h,t]
  | mul_X u j h =>
    rw [map_mul,map_mul,map_mul,h,aeval_X,sumRing_X]
    exact congrArg (_ * ·) (congrFun ((separated_map F.j i _).trans
      (congrArg (separated i) (funext F.layer_var))) j)

include F in
theorem sum_directions :
    ∃ U : Ultrafilter (Space n), Generic (U : Filter (Space n)) (fun a => separated i a.val) := by
  apply generic_exists
  intro q ne
  by_contra! h
  have v : F.sumRing i q = 0 :=
    Subtype.ext (ContinuousMap.ext (fun a => (F.sumRing_eval i q a).trans (h (M.base a))))
  apply ne
  have a := separated_independent i F.independent (Nat.cast_ne_zero.mpr F.positive.ne')
  exact a (by rw [← F.sumRing_map,v,map_zero,map_zero])

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
