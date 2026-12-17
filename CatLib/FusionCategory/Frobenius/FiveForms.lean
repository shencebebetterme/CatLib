/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:52:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChartTransfer
import Mathlib.Tactic.FinCases

/-! # All chamber equations reduce to the standard pentagon

For larger configurations only semisimplicity on four-point curves
is required. No new choices of representatives occur.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Sphere Hodge Boundary External groupCohomology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Hodge.Packets

theorem unique_five (p : Packets 5) : p = Five.chart := by
  have h₀ := p.positive
  have h₁ := p.ordered (show 0 < 1 by decide)
  have h₂ := p.ordered (show 1 < 2 by decide)
  have h₃ := p.ordered (show 2 < 3 by decide)
  have h₄ := p.ordered (show 3 < 4 by decide)
  have h₅ := p.bound
  have e : p.cut = Five.chart.cut := by
    funext i
    fin_cases i <;> simp [Five.chart] <;> omega
  cases p
  unfold Five.chart at *
  simp_all

variable (p : Packets n) (S : FourForms V r) (ρ : Representation ℂ (Ordered r n) V)
    (ss : EdgeSemisimple ρ p) [FiniteDimensional ℂ V]

local notation "R" => MonoidHom.comp ρ (Subgroup.subtype (group p r))
local notation "B" => Rep.of R

theorem chart_solve (hr : 0 < r) (five : FiveChamber r) (forms : FiveCompatible S)
    (b : cocycles₁ B) : ∃ u, p.ChartSolution S ρ ss b u := by
  have semi := p.chart_semisimple hr five ρ ss
  refine cocycle_by_atoms R semi (fun c => ∃ u, p.ChartSolution S ρ ss c u) ?_ ?_
    (p.chart_atom S ρ ss hr forms semi) b
  · exact ⟨fun _ => 0,p.chart_common S ρ ss 0 0 (fun g => by rw [map_zero,sub_zero]; rfl)⟩
  rintro c d ⟨u,h⟩ ⟨v,k⟩
  refine ⟨u+v,?_⟩
  intro s x y e
  obtain ⟨a,t,f⟩ := h e
  obtain ⟨a',t',f'⟩ := k e
  have add : restrict (c+d) (p.curve r e) = restrict c (p.curve r e) + restrict d (p.curve r e) := rfl
  simp only [Pi.add_apply,add,map_add,add_sub_add_comm,a,t,f,a',t',f']
  exact ⟨rfl,rfl,trivial⟩

theorem compatible_of_five (hr : 0 < r) (five : FiveChamber r) (forms : FiveCompatible S)
    (edge : EdgeSemisimple ρ p) : Compatible S ρ p := by
  apply compatible_of_primitives S ρ p edge
  intro b
  obtain ⟨u,hu⟩ := p.chart_solve S ρ edge hr five forms (restrict b (p.group r).subtype)
  refine ⟨u,?_⟩
  intro s x y e
  obtain ⟨a,t,f⟩ := hu e
  refine ⟨a.trans ?_,t.trans ?_,f⟩
  · exact congrArg b.val (p.step_val r x e.start)
  exact congrArg b.val (p.step_val r y e.finish)

end Hodge.Packets

namespace External

def LargerEdges (r : ℕ) : Prop :=
  ∀ {m : ℕ}, 6 ≤ m → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ (Ordered r m) W), ρ.IsSemisimpleRepresentation →
      ∀ p : Packets m, EdgeSemisimple ρ p

theorem orderedFormsAt_iff_five (hr : 0 < r) :
    OrderedFormsAt r ↔ FiveChamber r ∧ LargerEdges r := by
  constructor
  · intro forms
    refine ⟨forms.five_chamber,?_⟩
    intro m hm W _ _ _ ρ semi p
    obtain ⟨S,ch⟩ := forms W
    exact ((compatible_iff S ρ p).mp (ch (by omega) ρ semi p)).choose
  rintro ⟨five,edges⟩ W _ _ _
  obtain ⟨S,ch⟩ := five W
  refine ⟨S,?_⟩
  intro m hm ρ semi p
  rcases hm.eq_or_lt with rfl|lt
  · rw [p.unique_five]
    exact ch ρ semi
  exact p.compatible_of_five S ρ hr five ch (edges lt W ρ semi p)

end External
end CatLib.Frobenius
