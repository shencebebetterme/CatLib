/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 04:08:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineResidues

/-! # Ramification along valuations

The center of the valuation can lie on the boundary, including at
infinity. We use stabilizers of the residue map on a valued field
over the open. This also treats nondominant maps from curves.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace NormalExtension

variable {R A F K L : Type} [CommRing R] [Group A]
  {P : NormalExtension R} {D : R} {π : P.G →* A} {r : ℕ}

variable (P D) in
def valuationInertia : Set P.G :=
  {b | ∃ (L : Type) (_ : Field L) (y : P.S →+* L) (v : ValuationSubring L) (σ : L ≃+* L),
    y (algebraMap R _ D) ≠ 0 ∧ (∀ a, σ a ∈ v ↔ a ∈ v) ∧
    (∀ a ∈ v, v.valuation (σ a - a) < 1) ∧ ∀ s, y (b • s) = σ (y s)}

def Orders (P : NormalExtension R) (D : R) (π : P.G →* A) (r : ℕ) : Prop :=
  ∀ b ∈ P.valuationInertia D, π (b^r) = 1

theorem Specialization.orders [TopologicalSpace A] [Field K] [Field L] [Algebra K L]
    {x : R →+* K} (T : Specialization π x L) (nz : x D ≠ 0)
    {B : Type} [Group B] {j : A →* B} (h : P.Orders D (j.comp π) r)
    (v : ValuationSubring L) (g : Gal(L/K))
    (hv : ∀ a, g a ∈ v ↔ a ∈ v) (hg : ∀ a ∈ v, v.valuation (g a - a) < 1) :
    j (T.map (g^r)) = 1 := by
  obtain ⟨b,e,a⟩ := T.lift g
  have ne : T.point (algebraMap R _ D) ≠ 0 := by
    rw [T.above]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr nz
  rw [map_pow,← e,← map_pow]
  exact h b ⟨L,inferInstance,T.point,v,g.toRingEquiv,ne,hv,hg,a⟩

section
variable (P D r)

/-- Impose the power relations in the unramified quotient. -/
def powers : Subgroup (P.Fundamental D) :=
  (Subgroup.normalClosure ((fun b => P.project D (b^r)) '' P.valuationInertia D)).topologicalClosure

instance : (P.powers D r).Normal :=
  (Subgroup.normalClosure _).is_normal_topologicalClosure

instance : IsClosed (P.powers D r : Set (P.Fundamental D)) := isClosed_closure

abbrev Bounded := P.Fundamental D ⧸ P.powers D r

def bound : P.Fundamental D →* P.Bounded D r := QuotientGroup.mk' _

theorem continuous_bound : Continuous (P.bound D r) := QuotientGroup.continuous_mk

theorem surjective_bound : Function.Surjective (P.bound D r) :=
  QuotientGroup.mk'_surjective _

theorem bounded : P.Orders D ((P.bound D r).comp (P.project D)) r :=
  fun b hb => (QuotientGroup.eq_one_iff _).mpr
    ((Subgroup.normalClosure _).le_topologicalClosure
      (Subgroup.subset_normalClosure ⟨b,hb,rfl⟩))

end

theorem Orders.factor [TopologicalSpace A] [T2Space A]
    {f : P.Fundamental D →* A} (h : P.Orders D (f.comp (P.project D)) r) (c : Continuous f) :
    ∃ g : P.Bounded D r →* A, Continuous g ∧ ∀ x, g (P.bound D r x) = f x := by
  have sub : P.powers D r ≤ f.ker := by
    apply Subgroup.topologicalClosure_minimal _ _ (isClosed_singleton.preimage c :
      IsClosed (f ⁻¹' {1}))
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b,hb,rfl⟩
    exact h _ hb
  refine ⟨QuotientGroup.lift _ f sub,?_,fun _ => rfl⟩
  have u := P.continuous_bound D r
  exact (u.isClosedMap.isQuotientMap u (P.surjective_bound D r)).continuous_iff.mpr c

end NormalExtension
end CatLib.Frobenius.External.Companion.Affine
