/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:04:46 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Catalog
public import CatLib.Classification.RankFive.Integral.Rules
public import CatLib.FusionRing.Table.CodegreeMatrix

/-! # Verifying the permutation and codegree certificates -/

@[expose] public section
namespace CatLib.RankFive.Integral
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The two additional registry entries are dealt with at the level of
braided categories. -/
def Registered (m : Model) (n : ℕ) : Prop :=
  (∃ r : IntegralRule, m = r.model ∧ n = r.order) ∨ m = .tyC4 ∨ m = .lpr24

instance (m : Model) (n : ℕ) : Decidable (Registered m n) := by unfold Registered; infer_instance

private def verify (a : Record × Model × Flip) : Bool :=
  let e := a.2.2.atLabel
  decide (∀ i j, e i = e j → i = j) &&
  decide (∀ i j k, a.1.rule i j k = table a.2.1 (e i) (e j) (e k)) &&
  decide (Registered a.2.1 a.1.profile.total)

private theorem assignments : assigned.all verify = true := by decide +kernel

private theorem failures :
    traceFailures.all (fun r => decide ((r.rule.codegreeMatrix ^ 4).trace % 3 ≠
      (r.rule.codegreeMatrix ^ 2).trace % 3)) = true := by decide +kernel

/-- Exact alternatives after the Casimir test. -/
theorem record_cases {r : Record} (h : r ∈ records)
    (trace : (r.rule.codegreeMatrix ^ 4).trace % 3 = (r.rule.codegreeMatrix ^ 2).trace % 3) :
    (∃ m, FusionTable.Relabels r.rule (table m) ∧ Registered m r.profile.total) ∨
    ∃ q : Residual, r = q.record := by
  rcases List.mem_append.mp h with listed | rare
  · rcases List.mem_append.mp listed with named | fails
    · obtain ⟨⟨_,m,u⟩,mem,rfl⟩ := List.mem_map.mp named
      have ok := List.all_eq_true.mp assignments _ mem
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      let e := Equiv.ofBijective u.atLabel
        (Finite.injective_iff_bijective.mp (fun i j => ok.1.1 i j))
      exact .inl ⟨m,⟨e,ok.1.2⟩,ok.2⟩
    · exact False.elim ((of_decide_eq_true (List.all_eq_true.mp failures r fails)) trace)
  · obtain ⟨q,_,eq⟩ := List.mem_map.mp rare
    exact .inr ⟨q,eq.symm⟩

end CatLib.RankFive.Integral
