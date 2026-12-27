/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:48:06 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Erase

/-! # The final full twist disappears under strand deletion -/

@[expose] public section

open Function Equiv CatLib.ArtinBraid CatLib.Garside.Perm
open Path.Homotopic.Quotient renaming mk → pathClass
open scoped unitInterval

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m n : ℕ}

lemma sorted_strict (a : Ordered n) (ha : StrictMono fun i => (a.val i).re) :
    (sort a).val = a.val := by
  let b : Unordered n := ⟨a.val,fun i j h => key_lt_iff.mpr (.inl (ha h))⟩
  have h : sort a = b := sort_eq_iff.mpr ⟨1,rfl⟩
  exact congrArg Unordered.val h

lemma loop_eq_one_of_strict (γ : Path (base n) (base n))
    (h : ∀ t, StrictMono fun i => ((γ t).val i).re) : loop γ = 1 := by
  have ha (t) : Refines (base n).val (γ t).val 1 := by
    refine ⟨fun i j e => h t (lt_of_re_lt e),fun i j e => ?_⟩
    simp [base] at e
  have hh (t) : Refines (base n).val (γ t).val (change (base n) (γ t)) := by
    rw [change_eq (ha t)]; exact ha t
  have hb : Refines (base n).val (base n).val (change (base n) (base n)) := by
    rw [change_self]; exact Refines.refl _
  rw [← closePath_loop, chart_reduction γ hh hb, closePath_local, change_self,
    inv_one,geometric_one]

lemma rotate_init (t : I) (p : Perm (Fin (m+2)))
    (hp : p = 1 ∨ p = adjSwap (Fin.last m)) :
    StrictMono fun i : Fin (m+1) => (rotate (Fin.last m) t (p i.castSucc)).re := by
  intro k l h
  apply rotate_lt
  · rcases hp with rfl|rfl
    · exact Fin.castSucc_lt_castSucc_iff.mpr h
    · apply adjSwap_lt_adjSwap (Fin.castSucc_lt_castSucc_iff.mpr h)
      simp [Fin.ext_iff]; omega
  · rcases hp with rfl|rfl
    · simp [Fin.ext_iff];omega
    · simp only [Fin.ext_iff,adjSwap_val,Fin.val_castSucc,Fin.val_succ,Fin.val_last]
      split_ifs <;> omega

lemma erases_last_square (m : ℕ) :
    Erases (artinStrands (m+1) (GroupOn.σ (Fin.last m) ^ 2)) 1 := by
  let a := rotatedStrands (Fin.last m)
  have ha : labels a.endpoint = adjSwap (Fin.last m) := labels_relabel _ rfl
  have he : labels (a.stack a).endpoint = extend 1 := by
    rw [labels_stack,ha,adjSwap_mul_self,extend_one]
  rw [map_pow,artinStrands_generator,pow_two,← Strands.mkClass_stack]
  refine ⟨1,he,?_⟩
  let d := ((a.stack a).path.map (firstPoints (m+1)).continuous).cast
    (first_origin (m+1)).symm (first_endpoint he).symm
  apply loop_eq_one_of_strict d
  intro t
  let x := init ((a.stack a).path t)
  have hs : StrictMono fun i => (x.val i).re := by
    change StrictMono fun i : Fin (m+1) =>
      (((a.path.trans _) t).val i.castSucc).re
    rw [Path.trans_apply]
    split
    · exact rotate_init _ _ (.inl rfl)
    · change StrictMono fun i : Fin (m+1) =>
        (rotate (Fin.last m) _ (labels a.endpoint i.castSucc)).re
      rw [ha]
      exact rotate_init _ _ (.inr rfl)
  change StrictMono fun i => ((sort x).val i).re
  rw [sorted_strict x hs]
  exact hs

end
end CatLib.PlaneConfiguration
