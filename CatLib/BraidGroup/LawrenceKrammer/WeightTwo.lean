/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:00 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Local

/-! # The Lawrence–Krammer action on weight-two highest vectors

The explicit basis transports the Lawrence–Krammer action to the kernel of the raising
operator. The local calculation identifies every Artin generator with the normalized
R-matrix on the two corresponding positions. -/

@[expose] public section
noncomputable section

namespace CatLib.LawrenceKrammer.WeightTwo
open CatLib.ArtinBraid
open scoped Matrix

variable {K : Type*} [Field K] {q s : Kˣ} (hr : raiseTwoCoeff q s ≠ (0 : K)) (n : ℕ)

/-- The braid representation on the kernel of the raising operator. -/
def braid : GroupOn n →* (Module.End K (highest q s n))ˣ :=
  (Units.map ((Matrix.toLinAlgEquiv' (R := K) (n := Pair n)).trans
    ((equiv hr n).conjAlgEquiv K)).toMonoidHom).comp (rep (s⁻¹ ^ 2) (-q ^ 2) n)

/-- The mixed-coordinate basis intertwines every braid with its Lawrence–Krammer matrix. -/
theorem braid_equiv (g : GroupOn n) (x : Pair n → K) :
    (braid hr n g).val (equiv hr n x) =
      equiv hr n ((rep (s⁻¹ ^ 2) (-q ^ 2) n g).val *ᵥ x) := by
  change equiv hr n (Matrix.toLinAlgEquiv' (rep (s⁻¹ ^ 2) (-q ^ 2) n g).val
    ((equiv hr n).symm (equiv hr n x))) = _
  rw [LinearEquiv.symm_apply_apply, Matrix.toLinAlgEquiv'_apply]

/-- Each generator acts by the normalized crossing in the ambient word coordinates. -/
theorem braid_σ (i : Fin (n - 1)) (v : highest q s n) :
    ((braid hr n (GroupOn.σ i)).val v).val = crossing q s i v.val := by
  obtain ⟨x, rfl⟩ := (equiv hr n).surjective v
  rw [braid_equiv, rep_σ_val, equiv_apply, equiv_apply, crossing_lift]
  simp

include hr in
/-- The local crossings preserve the kernel of E. -/
theorem crossing_mem (i : Fin (n - 1)) {v : Space K} (hv : v ∈ highest q s n) :
    crossing q s i v ∈ highest q s n := by
  rw [← braid_σ hr n i ⟨v,hv⟩]
  exact Subtype.property _

/-- Generic weight-two braiding is faithful. -/
theorem braid_injective [CharZero K] (hind : AlgebraicIndependent ℚ ![(q : K), (s : K)]) :
    Function.Injective (braid hr n) := by
  have hi : AlgebraicIndependent ℤ ![((s⁻¹ ^ 2 : Kˣ) : K), ((-q ^ 2 : Kˣ) : K)] := by
    simpa using (algebraicIndependent_quantum q s hind).restrictScalars
      (R := ℤ) Rat.intCast_injective
  intro a b e
  apply rep_injective (s⁻¹ ^ 2) (-q ^ 2) hi n
  apply Units.ext
  exact ((Matrix.toLinAlgEquiv' (R := K) (n := Pair n)).trans
    ((equiv hr n).conjAlgEquiv K)).injective (congrArg Units.val e)

/-- A faithful action of the braid group on a space of highest vectors of dimension n choose 2.
The restriction of every generator is specified in ambient tensor coordinates. -/
theorem exists_faithful_action [CharZero K] (hind : AlgebraicIndependent ℚ ![(q : K), (s : K)]) :
    Module.finrank K (highest q s n) = n.choose 2 ∧
    ∃ ρ : GroupOn n →* (Module.End K (highest q s n))ˣ, Function.Injective ρ ∧
      ∀ (i : Fin (n-1)) (v : highest q s n),
        ((ρ (GroupOn.σ i)).val v).val = crossing q s i v.val := by
  have h := raiseTwoCoeff_ne_zero hind
  exact ⟨finrank_highest h n, braid h n, braid_injective h n hind, braid_σ h n⟩

end CatLib.LawrenceKrammer.WeightTwo
end
