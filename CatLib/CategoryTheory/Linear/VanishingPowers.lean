/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:16:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.PermutationAction
public import CatLib.RepresentationTheory.PermutationPositions
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Simultaneous vanishing of symmetric and alternating powers

If both projectors vanish then every sufficiently long iterate of the
endofunctor vanishes. Only the symmetric group action, additivity and
characteristic zero are needed here. Duality enters later in recovering
the vanishing of the original object.
-/

@[expose] public section
noncomputable section
namespace CatLib.InvolutiveCrossing
open CategoryTheory Preadditive Limits PermutationEigenspace
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] {T : C ⥤ C} (s : InvolutiveCrossing T) (V : C)

theorem adjacent_index {n : ℕ} {g} (h : s.Adjacent V n g) :
    ∃ i, i+1 < n ∧ g = s.adjacent V n i := by
  induction h with
  | head n => exact ⟨0,by omega,rfl⟩
  | next h ih =>
    obtain ⟨i,hi,rfl⟩ := ih
    exact ⟨i+1,by omega,rfl⟩

variable [Preadditive C] [T.Additive]

theorem neg_adjacent (n i : ℕ) (hi : i+1 < n) :
    s.neg.adjacent V n i = -s.adjacent V n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => cases n with
      | zero => omega
      | succ n => rfl
    | succ i => rw [adjacent,adjacent,ih i (by omega),T.map_neg]

variable (k : Type*) [Field k] [Linear k C]

/-- The permutation action by postcomposition on morphisms. -/
def onHom (Z : C) (N : ℕ) :
    Equiv.Perm (Fin N) →* Module.End k (Z ⟶ power T V N) where
  toFun σ := Linear.rightComp k Z (s.permutationAction V N σ).asHom
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp

variable [CharZero k]

/-- An invariant morphism vanishes if the projector on the last n
positions in the numbering (the innermost n factors) vanishes. -/
theorem zero_of_tail_invariant (U : C ⥤ C) [U.Additive] {n N : ℕ} (le : n ≤ N)
    (hz : s.projector V k n = 0) {Z : C} (f : Z ⟶ U.obj (power T V N))
    (hf : ∀ i : ℕ, i+1 < N → N ≤ i+n → f ≫ U.map (s.adjacent V N i) = f) : f = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d generalizing U with
  | zero =>
    have zero : s.sum V n = 0 :=
      (smul_eq_zero.mp hz).resolve_left (inv_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    have eq := s.comp_sum V U n f (by
      intro g h
      obtain ⟨i,hi,rfl⟩ := s.adjacent_index V h
      exact hf i hi (by omega))
    rw [zero,U.map_zero,comp_zero,← Nat.cast_smul_eq_nsmul k] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  | succ d ih =>
    apply ih (T ⋙ U) (by omega) f
    intro i hi e
    exact hf (i+1) (by omega) (by omega)

/-- The rectangle bound. The proof works for any involutive crossing. -/
theorem isZero_of_projectors {n m N : ℕ} (size : n*m < N)
    (sym : s.projector V k (n+1) = 0) (alt : s.neg.projector V k (m+1) = 0) :
    IsZero (power T V N) := by
  rw [IsZero.iff_id_eq_zero]
  by_contra nz
  let ρ := s.onHom V k (power T V N) N
  have h := dichotomy ρ n m Finset.univ ⊤ (fun _ _ _ _ _ _ => trivial)
    ⟨𝟙 _,trivial,nz⟩ (by simpa)
  rcases h with h | h
  · obtain ⟨le,v,ne,hv⟩ := positions ρ h
    apply ne
    apply s.zero_of_tail_invariant V k (𝟭 C) le sym v
    intro i hi e
    change v ≫ s.adjacent V N i = v
    rw [← s.permutationAction_adjacent V N i hi]
    exact (hv i hi e).trans (one_smul k v)
  · obtain ⟨le,v,ne,hv⟩ := positions ρ h
    apply ne
    apply s.neg.zero_of_tail_invariant V k (𝟭 C) le alt v
    intro i hi e
    change v ≫ s.neg.adjacent V N i = v
    rw [neg_adjacent s V N i hi, comp_neg, ← s.permutationAction_adjacent V N i hi]
    exact (congrArg Neg.neg (hv i hi e)).trans (by simp)

end CatLib.InvolutiveCrossing
