/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:47:36 +08:00
-/
module

public import CatLib.Modular.WZW.Dynkin

/-! # Additive generators for an integrable alcove

The fundamental labels at levels at most `k` generate every allowed
weight by successive additions inside the alcove.
-/

@[expose] public section
namespace CatLib.WZW
namespace DynkinType
variable (t : DynkinType)

theorem level_add (x y : Fin t.rank → ℕ) : t.level (x + y) = t.level x + t.level y := by
  simp only [level, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem level_single (i : Fin t.rank) : t.level (Pi.single i 1) = t.comark i := by
  simp [level, Pi.single_apply]

/-- Exactly the nodes whose fundamental labels are allowed at level `k`. -/
abbrev AllowedNode (k : ℕ) := {i : Fin t.rank // t.comark i ≤ k}

def fundamental (k : ℕ) (i : t.AllowedNode k) : Weight t k :=
  ⟨Pi.single i.val 1, by rw [level_single]; exact i.property⟩

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} {I : Type*}

/-- All labels can be obtained by adding the indicated dominant weights. -/
def AdditiveGenerators (g : I → Weight t k) : Prop :=
  ∀ a : Weight t k, ∃ w : List I, (w.map fun i => (g i).val).sum = a.val

theorem AdditiveGenerators.induction {g : I → Weight t k} (hg : AdditiveGenerators g)
    {P : Weight t k → Prop} (unit : P (vacuum t k))
    (add : ∀ (i : I) (a b : Weight t k), (g i).val + a.val = b.val → P a → P b)
    (a : Weight t k) : P a := by
  obtain ⟨w,hw⟩ := hg a
  induction w generalizing a with
  | nil =>
    have e : a = vacuum t k := Subtype.ext hw.symm
    exact e.symm ▸ unit
  | cons i w ih =>
    rw [List.map_cons, List.sum_cons] at hw
    have h := a.property
    rw [← hw, t.level_add] at h
    exact add i ⟨_, (Nat.le_add_left _ _).trans h⟩ a hw (ih _ rfl)

theorem fundamental_generates (t : DynkinType) (k : ℕ) :
    AdditiveGenerators (t.fundamental k) := by
  intro a
  induction a using WellFounded.induction (measure (fun b : Weight t k => t.level b.val)).wf with
  | h a ih =>
    by_cases h : ∀ i, a.val i = 0
    · exact ⟨[], (funext h).symm⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    let b := a.val - Pi.single i 1
    have e : Pi.single i 1 + b = a.val := by
      ext j
      by_cases he : j = i
      · subst j
        simp [b]
        omega
      · simp [b, he]
    have l : t.comark i + t.level b = t.level a.val := by
      rw [← e, t.level_add, t.level_single]
    have ci : t.comark i ≤ k := (Nat.le_add_right _ _).trans (l.le.trans a.property)
    have hb : t.level b < t.level a.val := l ▸ Nat.lt_add_of_pos_left (t.comark_pos i)
    obtain ⟨w,hw⟩ := ih ⟨b, hb.le.trans a.property⟩ hb
    refine ⟨⟨i,ci⟩ :: w, ?_⟩
    rw [List.map_cons, List.sum_cons, hw]
    exact e

end Weight
end CatLib.WZW
