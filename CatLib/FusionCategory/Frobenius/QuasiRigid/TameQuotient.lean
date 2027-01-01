/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:14:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.TameCurves
public import CatLib.FusionCategory.Frobenius.ChartFrobenius
public import CatLib.FusionCategory.Frobenius.TameKernel

/-! # The tame geometric group of an affine chart
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.OpenChart
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open NormalExtension
variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
    {D : MvPolynomial J k} {C : Constants P k} {p m e : ℕ}

variable (X : OpenChart C D) (p : ℕ)

/-- Remove just the pro-p elements of each geometric curve inertia. -/
def wildRelations : Subgroup X.B :=
  (Subgroup.normalClosure {x | x ∈ X.loops ⊤ ∧ Primary p x}).topologicalClosure

instance : (X.wildRelations p).Normal :=
  (Subgroup.normalClosure _).is_normal_topologicalClosure

instance : IsClosed (X.wildRelations p : Set X.B) := isClosed_closure

def tameGroup : ProfiniteGrp.{0} := by
  have := quotient_disconnected (X.wildRelations p) inferInstance
  exact ProfiniteGrp.of (X.B ⧸ X.wildRelations p)

def tameMap : X.B →* X.tameGroup p := QuotientGroup.mk' _

theorem tame_continuous : Continuous (X.tameMap p) := QuotientGroup.continuous_mk

theorem tame_onto : Surjective (X.tameMap p) := QuotientGroup.mk'_surjective _

theorem tame_ker : (X.tameMap p).ker = X.wildRelations p := QuotientGroup.ker_mk' _

variable {p} {X}

theorem tame_kill {x : X.B} (m : x ∈ X.loops ⊤) (a : Primary p x) :
    X.tameMap p x = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ((Subgroup.normalClosure _).le_topologicalClosure
    (Subgroup.subset_normalClosure ⟨m,a⟩))

theorem wild_le {H : Type} [Group H] {f : X.B →* H} (cl : IsClosed (f.ker : Set X.B))
    (kill : ∀ x ∈ X.loops ⊤, Primary p x → f x = 1) :
    (X.tameMap p).ker ≤ f.ker := by
  rw [X.tame_ker]
  apply Subgroup.topologicalClosure_minimal _ _ cl
  apply Subgroup.normalClosure_le_normal
  exact fun x h => kill x h.1 h.2

theorem tame_covers (X : OpenChart C D) (hp : p.Prime) : OnCovers p (X.tameMap p) := by
  apply TameKernel.covers _ hp
  refine ⟨by simp,?_⟩
  rw [X.tame_ker]
  apply closure_mono
  apply SetLike.coe_subset_coe.mpr
  apply Subgroup.normalClosure_mono
  rintro x ⟨h,a⟩
  exact .inr ⟨X.tame_ker p ▸ (show x ∈ (X.tameMap p).ker from tame_kill h a),a⟩

theorem factor_tame {H : Type} [Group H] [TopologicalSpace H] [T2Space H]
    {f : X.B →* H} (c : Continuous f)
    (kill : ∀ x ∈ X.loops ⊤, Primary p x → f x = 1) :
    ∃ g : X.tameGroup p →* H, Continuous g ∧ ∀ x, g (X.tameMap p x) = f x := by
  have k := wild_le (X := X) (f := f) (isClosed_eq c continuous_const) kill
  rw [X.tame_ker] at k
  refine ⟨QuotientGroup.lift _ f k,?_,fun _ => rfl⟩
  have u := X.tame_continuous p
  exact (u.isClosedMap.isQuotientMap u (X.tame_onto p)).continuous_iff.mpr c

end CatLib.Frobenius.External.Companion.Affine.OpenChart
