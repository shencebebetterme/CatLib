/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:44:31 +08:00
-/
module

public import CatLib.Models.SlTwo.E7Multiplication
public import CatLib.Models.SlTwo.ExtensionRank
public import CatLib.FusionCategory.FusionChannels.SeparableAlgebra

/-! # The E₇ module category at level sixteen

The algebra supported at weights zero, eight and sixteen pairs each
summand nontrivially into the vacuum. It is connected and separable.
Its category of right modules has seven simple classes. This realizes
the exceptional diagram of Coxeter number eighteen.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E7
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def algebra : Mon (SU2 16) := product.algebra (data 16).recoupling assoc

theorem connected : Module.finrank ℂ (𝟙_ (SU2 16) ⟶ algebra.X) = 1 := product.connected

theorem separable : IsSeparableAlgebraObject algebra.X := by
  apply product.separable (data 16).recoupling assoc
  intro i hi
  refine ⟨i,?_⟩
  have c : exponent i i (channels 16).unit = some (if i=8 then 1 else 0) :=
    (by decide +kernel : ∀ i ∈ support, exponent i i (channels 16).unit =
      some (if i=8 then 1 else 0)) i hi
  change eval (exponent i i _) ≠ 0
  rw [c,eval]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr scale_ne)

theorem mult (i : Weight 16) : Module.finrank ℂ (line 16 i ⟶ algebra.X) =
    if i.val ∈ ({0,8,16} : Finset ℕ) then 1 else 0 := by
  refine (product.multiplicity i).trans ?_
  have h : i ∈ product.supp ↔ i.val ∈ ({0,8,16} : Finset ℕ) :=
    (by decide +kernel : ∀ j, j ∈ product.supp ↔ j.val ∈ ({0,8,16} : Finset ℕ)) i
  simp only [h]

theorem rank : Nat.card (SimpleClass (RightModules algebra.X)) = 7 :=
  rank_e7 algebra.X separable mult

open scoped MonoidalLeftAction

/-- Spin one half gives the trivalent diagram with arms of lengths
one, two and three on the actual category of right modules. -/
theorem graph :
    ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules algebra.X) ≃ G.V),
      G.HasThreeArms 1 2 ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line 16 1 ⊙ₗ i.rep) :=
  trivalent_graph_of_rank (by decide) algebra.X separable connected rank
    fun _ => RootedGraph.e7_of_rank

end CatLib.SlTwo.SU2.E7
