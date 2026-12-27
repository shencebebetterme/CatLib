/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:00 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.InvariantBlock
public import CatLib.BraidGroup.Burau

/-! # Restriction to fewer strands in reduced Burau coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid.Burau
variable {k : Type*} [Field k] (v : kˣ) {m n : ℕ}

/-- Read the first `m−1` coordinates. -/
def restrict (h : m ≤ n) : (Fin (n-1) → k) →ₗ[k] (Fin (m-1) → k) where
  toFun x i := x (Fin.castLE (Nat.sub_le_sub_right h 1) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_surjective (h : m ≤ n) : Function.Surjective (restrict (k := k) h) := by
  intro y
  refine ⟨fun i => if hi : i.val < m-1 then y ⟨i.val,hi⟩ else 0, ?_⟩
  ext i
  exact dite_eq_left i.isLt

/-- Any braid using only the first `m` strands acts on the coordinate quotient
as the corresponding braid on `m` strands. -/
theorem exists_restrict (h : m ≤ n) (g : GroupOn m) :
    ∃ t : GroupOn n, ∀ x, restrict h (action v n t x) = action v m g (restrict h x) := by
  let S : Subgroup (GroupOn m) :=
    { carrier := {g | ∃ t : GroupOn n, ∀ x,
        restrict h (action v n t x) = action v m g (restrict h x)}
      one_mem' := ⟨1, fun x => by simp⟩
      mul_mem' := by
        rintro g g' ⟨t,ht⟩ ⟨u,hu⟩
        exact ⟨t*u, fun x => by simp [ht,hu]⟩
      inv_mem' := by
        rintro g ⟨t,ht⟩
        refine ⟨t⁻¹, fun x => ?_⟩
        apply (action v m g).injective
        rw [← ht, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel,
          ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel]
        simp }
  refine PresentedGroup.generated_by _ S (fun i => ?_) g
  let f := Fin.castLE (Nat.sub_le_sub_right h 1)
  change ∃ t : GroupOn n, ∀ x,
    restrict h (action v n t x) = action v m (generator m i) (restrict h x)
  refine ⟨generator n (f i), fun x => ?_⟩
  rw [action_generator, action_generator]
  ext j
  change step v (f i) x (f j) = step v i (restrict h x) j
  have e : f i = f j ↔ i = j := (Fin.castLE_injective _).eq_iff
  simp only [step_apply, changeVector, e]
  rfl

theorem exists_infinite_order_mono (h : m ≤ n)
    (hu : ∃ g, ¬ IsOfFinOrder ((projective v m).conjugation (projective v m) g)) :
    ∃ t, ¬ IsOfFinOrder ((projective v n).conjugation (projective v n) t) := by
  obtain ⟨g,hg⟩ := hu
  obtain ⟨t,ht⟩ := exists_restrict v h g
  refine ⟨t, fun ho => ?_⟩
  obtain ⟨d,hd,he⟩ := ho.exists_pow_eq_one
  obtain ⟨s,hs⟩ := ((projective v n).conjugation_pow_eq_one_iff t d).mp he
  refine hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨d,hd,
    ((projective v m).conjugation_pow_eq_one_iff g d).mpr ⟨s, ?_⟩⟩)
  have ih (x : Fin (n-1) → k) (j : ℕ) :
      restrict h (((projective v n).ρ t ^ j) x) =
        ((projective v m).ρ g ^ j) (restrict h x) := by
    induction j with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change restrict h (action v n t (((projective v n).ρ t ^ j) x)) =
        action v m g (((projective v m).ρ g ^ j) (restrict h x))
      exact (ht _).trans (congrArg (action v m g) ih)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y,rfl⟩ := restrict_surjective h x
  rw [← ih, hs]
  exact map_smul (restrict h) s y

end CatLib.ArtinBraid.Burau
