/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:37:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CurveInertia
public import CatLib.FusionCategory.Frobenius.FrobeniusExtension

/-! # The arithmetic and geometric groups of an affine chart

We allow a quotient of the full arithmetic group. Every inertia element
along a curve belongs to the geometric subgroup. We can therefore
impose power relations there, before choosing any Frobenius action.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set NormalExtension

variable {J k : Type} [Field k] [Finite k] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : Constants P k}

structure OpenChart (C : Constants P k) (D : MvPolynomial J k) where
  A : ProfiniteGrp.{0}
  π : P.G →* A
  cont : Continuous π
  onto : Function.Surjective π
  unramified : P.Unramified D π
  d : A →* ProInt
  continuous_degree : Continuous d
  degree : ∀ g, d (π g) = C.degree g

namespace OpenChart

/-- The full group defined using all point stabilizers over the open. -/
def full (C : Constants P k) (D : MvPolynomial J k) : OpenChart C D where
  A := by
    have := quotient_disconnected (P.relations D) inferInstance
    exact ProfiniteGrp.of (P.Fundamental D)
  π := P.project D
  cont := P.continuous_project D
  onto := P.surjective_project D
  unramified := P.unramified D
  d := (C.on_open D).choose
  continuous_degree := (C.on_open D).choose_spec.1
  degree := (C.on_open D).choose_spec.2

variable (X : OpenChart C D)

theorem surjective_degree : Function.Surjective X.d := by
  intro z
  obtain ⟨g,rfl⟩ := C.surjective (MvPolynomial.eval (fun _ => 0)) z
  exact ⟨_,X.degree g⟩

def B : ProfiniteGrp.{0} := by
  have closed : IsClosed (X.d.ker : Set X.A) := (isClosed_eq X.continuous_degree continuous_const)
  have : CompactSpace X.d.ker := isCompact_iff_compactSpace.mp closed.isCompact
  exact ProfiniteGrp.of X.d.ker

def i : X.B →* X.A := X.d.ker.subtype

theorem exact_degree : X.d.ker = X.i.range := (Subgroup.range_subtype _).symm

theorem inclusion : NormalInclusion X.i :=
  ⟨continuous_subtype_val,Subtype.val_injective,by rw [← X.exact_degree]; infer_instance⟩

variable (H : Subgroup P.G) (r : ℕ)

/-- Restrict the inertia tests to a subgroup, for instance the group
fixing the ordering of the roots. -/
def loops : Set X.B :=
  {x | ∃ b ∈ P.curveInertia D, b ∈ H ∧ X.π b = X.i x}

theorem geometric {b : P.G} (m : b ∈ P.curveInertia D) (h : b ∈ H) :
    ∃ x ∈ X.loops H, X.π b = X.i x :=
  ⟨(⟨X.π b,(X.degree b).trans (C.valuation_inertia b (curve_valuation m))⟩ : X.d.ker),
    ⟨b,m,h,rfl⟩,rfl⟩

def relations : Subgroup X.B :=
  (Subgroup.normalClosure ((fun x => x^r) '' X.loops H)).topologicalClosure

instance : (X.relations H r).Normal :=
  (Subgroup.normalClosure _).is_normal_topologicalClosure

instance : IsClosed (X.relations H r : Set X.B) := isClosed_closure

def quotient : ProfiniteGrp.{0} := by
  have := quotient_disconnected (X.relations H r) inferInstance
  exact ProfiniteGrp.of (X.B ⧸ X.relations H r)

def s : X.B →* X.quotient H r := QuotientGroup.mk' _

theorem continuous_s : Continuous (X.s H r) := QuotientGroup.continuous_mk

theorem onto_s : Function.Surjective (X.s H r) := QuotientGroup.mk'_surjective _

theorem ker_s : (X.s H r).ker = X.relations H r := QuotientGroup.ker_mk' _

theorem kills (x : X.B) (m : x ∈ X.loops H) : X.s H r (x^r) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr
    ((Subgroup.normalClosure _).le_topologicalClosure
      (Subgroup.subset_normalClosure ⟨x,m,rfl⟩))

end OpenChart
end CatLib.Frobenius.External.Companion.Affine
