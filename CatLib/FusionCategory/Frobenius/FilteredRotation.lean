/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:40:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpectralFiltration
public import CatLib.FusionCategory.Frobenius.SplittingByPencils

/-! # Filtration transport without a splitting assumption -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

namespace Spectrum

variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup E] [Module ℂ E] {S : End ℂ V} {T : End ℂ W} {R : End ℂ E}
    {a b : ℂ} {x : V} {y : W}

open Regular FusionMultiplicity.Rules.Slots
variable {G : Type} [Group G] {ρ : Representation ℂ G V}
    {ℓ p r : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

variable [FiniteDimensional ℂ V]

variable {L : (End ℂ V)ˣ} {u : End ℂ (imageAlgebra ρ)}

theorem equal_filtrations (e : ∀ X, (u X).val = changeBasis L L X.val) {f : G}
    (l : LowerBound (lhs ρ f * u)) (r : LowerBound (rhs ρ f * u)) (t : ℝ) :
    above (ρ f * L.val) t = above L.val t := by
  have x (X : imageAlgebra ρ) (v : V) :
      (ρ f * L.val) (X.val v) = ((lhs ρ f * u) X).val (L.val v) := by
    rw [End.mul_apply (lhs ρ f),left_apply,e]
    simp only [changeBasis,← End.mul_apply, mul_assoc,L.inv_val,mul_one]
  have y (X : imageAlgebra ρ) (v : V) :
      L.val (X.val v) = ((rhs ρ f * u) X).val ((ρ f * L.val) v) := by
    rw [End.mul_apply (rhs ρ f),right_apply,e]
    simp only [changeBasis,← End.mul_apply]
    rw [mul_assoc _ (ρ f⁻¹),← mul_assoc (ρ f⁻¹),← map_mul,inv_mul_cancel,
      map_one,one_mul,mul_assoc _ L.inv,L.inv_val,mul_one]
  exact le_antisymm (fun _ h => lower_product (imageAlgebra ρ).val.toLinearMap
    (R := L.val) (T := ρ f * L.val) (S := rhs ρ f * u) y r 1 h) (fun _ h =>
    lower_product (imageAlgebra ρ).val.toLinearMap (R := ρ f * L.val) (T := L.val) (S := lhs ρ f * u) x l 1 h)

theorem pure_conjugation (e : ∀ X, (u X).val = changeBasis L L X.val)
    (p : radial L.val = 1) : radial u = 1 := by
  have k (X : imageAlgebra ρ) (v : V) : L.val (X.val v) = (u X).val (L.val v) := by
    rw [e]
    simp only [changeBasis,← End.mul_apply,mul_assoc,L.inv_val,mul_one]
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have a := multiply (imageAlgebra ρ).val.toLinearMap (S := u) (T := L.val)
    (R := L.val) k X v
  rw [p,End.one_apply,End.one_apply] at a
  exact a.symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- Regular left and right weight bounds give equality of filtrations.
If the initial frame is pure, they also give splitting on this pair. -/
theorem filtered_rotation {x y : G} {f : FreePair} {L : End ℂ V} (u : IsUnit L)
    (c : PlaceContinuous κ.toRingHom ρ) (h : Avoids κ p ρ)
    (w : WeightedWord κ p r f)
    (t : x^r = 1) (z : y^r = 1) (a : Commute (ρ x) L)
    (b : Commute (ρ y) (ρ (evaluate x y f) * L)) :

    (∀ t, above (ρ (evaluate x y f) * L) t = above L t) ∧
    (radial L = 1 → (pair ρ x y).IsSemisimpleRepresentation ∧
      radial (ρ (evaluate x y f) * L) = 1) := by
  obtain ⟨L,rfl⟩ := u
  have d : PlaceContinuous κ.toRingHom (pair ρ x y) := c.comp (evaluate x y).continuous
  have m : Avoids κ p (pair ρ x y) := h.pull (evaluate x y).toMonoidHom
  obtain ⟨v,e,i,j,k⟩ := Regular.bounds (L := L) w d (left_avoids m) (right_avoids m)
    (by rw [pair_apply,evaluate_first,← map_pow,t,map_one])
    (by rw [pair_apply,evaluate_second,← map_pow,z,map_one])
    (by rw [pair_apply,evaluate_first]; exact a.symm)
    (by rw [pair_apply,pair_apply,evaluate_second]; exact b.symm)
  refine ⟨equal_filtrations (ρ := pair ρ x y) (f := f) e i j,fun p => ?_⟩
  have s := Pencil.regular_implies_splitting (k (fun z a =>
    (pure.mp (pure_conjugation e p) z (root.mpr a)).le)).1
  exact ⟨s,(equal_of_balanced s e i j).trans p⟩

end Spectrum

end CatLib.Frobenius.Growth
