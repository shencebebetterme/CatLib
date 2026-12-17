/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:12:01 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Direct
public import papers.P20261216_Shen_PivotalHeight.Impl.AdjointRows

/-! # Theorem 10.4 and minimality among direct Ising gluings -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]
  {e : Fin 3 ≃ SimpleClass (LocalModules R)} {B : Blocks e}

/-- The numerical and categorical conclusion on the category obtained
from the adjoint embedding by the direct gluing. -/
theorem theorem_10_4 (G : Direct B) (V : AdjointRows.Embedding e) :
    B.boundary.rank = 24 ∧ B.boundary.height = 1 ∧
    Nat.card (PivotalStructure B.boundary.C) = 2 ∧
    (∀ p : PivotalStructure B.boundary.C, orderOf (pivotalSlopeAut ℂ p) = 2) ∧
    ¬ AdmitsSphericalStructure B.boundary.C := by
  obtain ⟨rank,lifts,_⟩ := proposition_10_3 G
  let a : branch e 0 ≅ R := (LocalModules.forget R).mapIso (Blocks.vacuumIso G.h 0 G.unit)
  have four : Module.finrank ℂ (R ⟶ R) = 4 :=
    (Linear.homCongr ℂ a a).finrank_eq.symm.trans (V.matrix 0 0)
  obtain ⟨ht,count,all⟩ := lifts.height (n := 1) V.counting V.squareOrder
  have one : B.boundary.height = 1 := by simpa using ht
  refine ⟨by rw [rank,four],one,count,all,?_⟩
  rw [← pivotalHeight_eq_zero_iff]
  exact fun zero => one_ne_zero (one.symm.trans zero)

/-- The minimum is taken over *all* direct Ising gluings of height one,
including those with an arbitrary positive third factor. -/
def DirectRank (d : ℕ) : Prop :=
  ∃ (N : Witt.Model ℂ) (T : N.C) (_ : MonObj T)
    (a : Fin 3 ≃ SimpleClass (LocalModules T)) (D : Blocks a),
    Nonempty (Direct D) ∧ D.boundary.height = 1 ∧ D.boundary.rank = d

theorem theorem_10_4_minimal (G : Direct B) (V : AdjointRows.Embedding e) :
    IsLeast {d | DirectRank d} 24 := by
  have h := theorem_10_4 G V
  refine ⟨⟨M,R,inferInstance,e,B,⟨G⟩,h.2.1,h.1⟩,?_⟩
  rintro d ⟨N,T,m,a,D,⟨H⟩,ht,rfl⟩
  exact H.minimal ht

end CatLib.PivotalHeight
