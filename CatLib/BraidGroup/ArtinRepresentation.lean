/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/ArtinFaithful, Braid/ArtinEndomorphism, Braid/ArtinEndomorphism, Braid/Artin/Proofs.
-/
module

public import CatLib.BraidGroup.Reduction.Comparison
public import CatLib.GroupTheory.FreeGroup.Artin

@[expose] public section

/-!
# Artin's action of the braid groups on a free group is faithful

By Property C every non-trivial braid, or its inverse, is represented by a `σ_i`-positive word,
and by Larue's lemma such a word does not act trivially in Artin's action on the free group on
`x_0, x_1, …`. Hence the action `CatLib.ArtinBraid.GroupOn.artinAction n` is faithful
(`CatLib.ArtinBraid.GroupOn.artinAction_injective`).

The same two properties show that the braid groups have no torsion
(`CatLib.ArtinBraid.GroupOn.pow_ne_one`).
-/

namespace CatLib.ArtinBraid

namespace GroupOn

variable {n : ℕ}

/-- **Artin's theorem.** Artin's action of the braid group on a free group is faithful: a braid
that fixes every element of the free group is trivial. -/
theorem artinAction_injective (n : ℕ) : Function.Injective (artinAction n) := by
  rw [injective_iff_map_eq_one]
  intro β hβ
  rcases eq_one_or_exists_pos β with h | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact h
  · exact absurd hβ (artinAction_mk_mk_ne_one_of_pos h3 h1 h2)
  · refine absurd ?_ (artinAction_mk_mk_ne_one_of_pos h3 h1 h2)
    rw [h4, map_inv, hβ, inv_one]

/-- The `k`-fold concatenation of a `σ_i`-positive word, for `k ≥ 1`, is `σ_i`-positive. -/
theorem pos_flatten_replicate {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}
    (hge : ∀ l ∈ w, i ≤ l.1) (hpos : (i, true) ∈ w) (hneg : (i, false) ∉ w) {k : ℕ}
    (hk : k ≠ 0) :
    (∀ l ∈ (List.replicate k w).flatten, i ≤ l.1) ∧ (i, true) ∈ (List.replicate k w).flatten ∧
      (i, false) ∉ (List.replicate k w).flatten := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨w', hw', hl'⟩ := List.mem_flatten.1 hl
    rw [List.eq_of_mem_replicate hw'] at hl'
    exact hge l hl'
  · exact List.mem_flatten.2 ⟨w, List.mem_replicate.2 ⟨hk, rfl⟩, hpos⟩
  · intro hl
    obtain ⟨w', hw', hl'⟩ := List.mem_flatten.1 hl
    rw [List.eq_of_mem_replicate hw'] at hl'
    exact hneg hl'

/-- The braid groups are torsion-free: a positive power of a non-trivial braid is not trivial. -/
theorem pow_ne_one {β : GroupOn n} (hβ : β ≠ 1) {k : ℕ} (hk : k ≠ 0) : β ^ k ≠ 1 := by
  have key : ∀ {i : Fin (n - 1)} {w : List (Fin (n - 1) × Bool)}, (∀ l ∈ w, i ≤ l.1) →
      (i, true) ∈ w → (i, false) ∉ w → mk n (FreeGroup.mk w) ^ k ≠ 1 := by
    intro i w hge hpos hneg
    obtain ⟨h1, h2, h3⟩ := pos_flatten_replicate hge hpos hneg hk
    rw [← map_pow, FreeGroup.pow_mk]
    exact mk_mk_ne_one_of_pos h1 h2 h3
  rcases eq_one_or_exists_pos β with h | ⟨i, w, h1, h2, h3, rfl⟩ | ⟨i, w, h1, h2, h3, h4⟩
  · exact absurd h hβ
  · exact key h3 h1 h2
  · intro h
    refine key h3 h1 h2 ?_
    rw [h4, inv_pow, h, inv_one]

end GroupOn

end CatLib.ArtinBraid

/-!
# Artin's endomorphisms of a free group of finite rank

## Main definitions

* `CatLib.ArtinBraid.artinEndomorphism i`: the endomorphism of the free group of rank `n` attached to the
  `i`-th generator of the braid group on `n` strands.
-/

noncomputable section

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- For `i < n - 1`, the endomorphism of the free group on `x_0, …, x_{n-1}` with
`x_i ↦ x_i x_{i+1} x_i⁻¹` and `x_{i+1} ↦ x_i` that fixes the other generators.

See more: shpilrain-representing-braids-automorphisms p.2
Convention: the generators and the index count from `0`, so this is the sources' map for `σ_{i+1}`. -/
def artinEndomorphism (i : Fin (n - 1)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.artinHom ⟨i, by omega⟩ ⟨i + 1, by omega⟩

end CatLib.ArtinBraid

/-!
# Artin's representation in finite rank

Artin's endomorphisms of the free group of rank `n` are the restrictions of the automorphisms of
Artin's action on the free group on `x_0, x_1, …`, so their representation of the braid group is
faithful.

## Main results

* `CatLib.ArtinBraid.artinEndomorphism_bijective`.
* `CatLib.ArtinBraid.exists_artinRepresentation`, `CatLib.ArtinBraid.artinRepresentation_injective`.
-/

open Function

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- Artin's endomorphism is an automorphism. -/
theorem artinEndomorphism_bijective (i : Fin (n - 1)) : Bijective (artinEndomorphism i) :=
  (FreeGroup.artinEquiv (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩
    (Fin.ne_of_val_ne i.val.succ_ne_self.symm)).bijective

/-- Artin's endomorphisms give a representation of the braid group. -/
theorem exists_artinRepresentation (n : ℕ) :
    ∃ ρ : GroupOn n →* MulAut (FreeGroup (Fin n)),
      ∀ i x, ρ (GroupOn.σ i) x = artinEndomorphism i x := by
  let f : Fin (n - 1) → MulAut (FreeGroup (Fin n)) := fun i =>
    FreeGroup.artinEquiv ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.ne_of_val_ne i.val.succ_ne_self.symm)
  refine ⟨GroupOn.lift f (fun i j h => ?_) (fun i j h => ?_), fun i x => ?_⟩
  · ext g : 1
    exact DFunLike.congr_fun (FreeGroup.artinHom_comm (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g
  · ext g : 1
    have hb : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
    show FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g)) =
      FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ (FreeGroup.artinHom _ _ g))
    rw [hb]
    exact DFunLike.congr_fun (FreeGroup.artinHom_braid (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)) g
  · rw [GroupOn.lift_σ]
    rfl

/-- A representation that sends the generators to Artin's endomorphisms is Artin's action on the
free group on `x_0, x_1, …`, restricted to the first `n` letters. -/
theorem map_val_artinRepresentation {ρ : GroupOn n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ i x, ρ (GroupOn.σ i) x = artinEndomorphism i x) (b : GroupOn n)
    (x : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (ρ b x) = GroupOn.artinAction n b (FreeGroup.map Fin.val x) := by
  obtain ⟨w, rfl⟩ : ∃ w, GroupOn.mk n w = b := PresentedGroup.mk_surjective _ b
  have hσ : ∀ (i : Fin (n - 1)) y, FreeGroup.map Fin.val (ρ (GroupOn.σ i) y) =
      GroupOn.artinAction n (GroupOn.σ i) (FreeGroup.map Fin.val y) := fun i y => by
    rw [hρ, GroupOn.artinAction_σ, artinAut_apply]
    exact DFunLike.congr_fun (f := (FreeGroup.map Fin.val).comp (artinEndomorphism i))
      (g := (FreeGroup.artinHom i.val (i.val + 1)).comp (FreeGroup.map Fin.val))
      (FreeGroup.ext_hom _ _ fun z => by
        simp only [MonoidHom.comp_apply, FreeGroup.map.of, artinEndomorphism, FreeGroup.artinHom,
          FreeGroup.lift_apply_of, FreeGroup.artinFun, Fin.ext_iff]
        split_ifs <;> simp) y
  induction w using FreeGroup.induction_on generalizing x with
  | one => simp
  | of i => exact hσ i x
  | inv_of i _ =>
    have := hσ i ((ρ (GroupOn.σ i))⁻¹ x)
    rw [MulAut.apply_inv_self] at this
    rw [map_inv, map_inv, map_inv]
    show FreeGroup.map Fin.val ((ρ (GroupOn.σ i))⁻¹ x) =
      (GroupOn.artinAction n (GroupOn.σ i))⁻¹ (FreeGroup.map Fin.val x)
    rw [this, MulAut.inv_apply_self]
  | mul v w hv hw => simp only [map_mul, MulAut.mul_apply, hv, hw]

/-- Artin's action fixes the letters from `n` on. -/
theorem artinAction_of_ge (b : GroupOn n) {k : ℕ} (hk : n ≤ k) :
    GroupOn.artinAction n b (FreeGroup.of k) = FreeGroup.of k := by
  obtain ⟨w, rfl⟩ : ∃ w, GroupOn.mk n w = b := PresentedGroup.mk_surjective _ b
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    show GroupOn.artinAction n (GroupOn.σ i) _ = _
    rw [GroupOn.artinAction_σ, artinAut_apply,
      FreeGroup.artinHom_of_ne (by omega) (by omega)]
  | inv_of i h =>
    rw [map_inv, map_inv, MulAut.inv_apply, MulEquiv.symm_apply_eq, h]
  | mul v w hv hw => rw [map_mul, map_mul, MulAut.mul_apply, hw, hv]

/-- **Faithfulness.** A representation that sends the generators to Artin's endomorphisms is
injective. -/
theorem artinRepresentation_injective {ρ : GroupOn n →* MulAut (FreeGroup (Fin n))}
    (hρ : ∀ i x, ρ (GroupOn.σ i) x = artinEndomorphism i x) : Injective ρ := by
  refine (injective_iff_map_eq_one ρ).2 fun b hb => GroupOn.artinAction_injective n ?_
  rw [map_one]
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k => ?_)
  rcases lt_or_ge k n with hk | hk
  · have := map_val_artinRepresentation hρ b (FreeGroup.of ⟨k, hk⟩)
    rw [hb] at this
    simpa using this.symm
  · exact artinAction_of_ge b hk

end CatLib.ArtinBraid

namespace CatLib.ArtinBraid

/-- **Faithfulness of the Artin representation.**

Route: as in the source. Artin's maps are automorphisms (`CatLib.ArtinBraid.artinEndomorphism_bijective`) and
give a representation (`CatLib.ArtinBraid.exists_artinRepresentation`). Dehornoy's theorem, part (a), is
`CatLib.ArtinBraid.GroupOn.eq_one_or_exists_pos`: a braid is trivial, or it or its inverse has a word in
which the first generator that occurs is only positive. The source's lemma, that such a word acts
nontrivially, is `CatLib.ArtinBraid.GroupOn.artinAction_mk_mk_ne_one_of_pos`. Departure: the image of this
generator is shown to end in its inverse, as in Larue's proof, where the source counts occurrences;
and the braids act on countably many letters first (`CatLib.ArtinBraid.map_val_artinRepresentation`). -/
theorem artinRepresentation_faithful (n : ℕ) :
    (∀ i : Fin (n - 1), Bijective (artinEndomorphism i)) ∧
      (∃! ρ : GroupOn n →* MulAut (FreeGroup (Fin n)),
        ∀ i x, ρ (GroupOn.σ i) x = artinEndomorphism i x) ∧
        (∀ ρ : GroupOn n →* MulAut (FreeGroup (Fin n)),
          (∀ i x, ρ (GroupOn.σ i) x = artinEndomorphism i x) → Injective ρ) ∧
          ∃ K : Subgroup (MulAut (FreeGroup (Fin n))), Nonempty (GroupOn n ≃* K) := by
  obtain ⟨ρ, hρ⟩ := exists_artinRepresentation n
  exact ⟨artinEndomorphism_bijective, ⟨ρ, hρ, fun ρ' h => GroupOn.hom_ext fun i =>
    MulEquiv.ext fun x => (h i x).trans (hρ i x).symm⟩,
    fun _ h => artinRepresentation_injective h,
    _, ⟨MonoidHom.ofInjective (artinRepresentation_injective hρ)⟩⟩

end CatLib.ArtinBraid
