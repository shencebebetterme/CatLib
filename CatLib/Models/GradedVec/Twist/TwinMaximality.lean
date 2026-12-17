/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:23:42 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinExtensions

/-! # Recognizing sub-Lagrangian algebras by the subgroup interval

Every embedding into a target block at y gives F ≤ yF'y⁻¹ ≤ yH'y⁻¹ ≤ H.
A non-Lagrangian target has strict middle inclusion. This gives a converse
to the subgroup test used in *Twin Algebras*, Corollary II.12.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P D : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- The sub-Lagrangian algebras are exactly those with F ⋖ H in
the subgroup lattice. In particular this test is independent of γ and ε. -/
theorem subLagrangian_iff : P.IsSubLagrangian h n ↔
    P.F ≠ P.H ∧ ∀ K : Subgroup G, P.F ≤ K → K ≤ P.H → K = P.F ∨ K = P.H := by
  constructor
  · intro s
    exact ⟨mt (P.lagrangian_iff h n).mpr s.nonlagrangian,s.no_intermediate P h n⟩
  rintro ⟨ne,no⟩
  refine ⟨P.connectedEtale h n,mt (P.lagrangian_iff h n).mp ne,?_⟩
  rintro B et nonlag ⟨m⟩
  obtain ⟨T,⟨i⟩⟩ := exists_etaleDatum h n B et
  let f := m ≫ i.hom
  obtain ⟨y,c,e⟩ := exists_targetBlock f
  have le := e.support
  have sub := e.stabilizer
  rw [supportAt_one] at le
  rw [stabilizerAt_one] at sub
  have strict : T.supportAt y ≠ T.stabilizerAt y := by
    intro eq
    have card : Nat.card T.F = Nat.card T.H := by
      rw [← T.card_supportAt y,← T.card_stabilizerAt y,eq]
    let u : (T.algebra h n).X ≅ B.X := (Mon.forget _).mapIso i.symm
    let : IsMonHom u.hom := i.inv.isMonHom_hom
    exact nonlag (((T.lagrangian_iff h n).mpr (Subgroup.eq_of_le_of_card_ge T.le card.ge)).of_iso u)
  have mid := T.supportAt_le y
  have su := (no _ le (mid.trans sub)).resolve_right
    (fun eq => strict (le_antisymm mid (sub.trans eq.ge)))
  have st := (no _ (le.trans mid) sub).resolve_left
    (fun eq => strict (le_antisymm mid (eq.le.trans le)))
  have dim : fusionFPDim ℂ (P.algebra h n).X = fusionFPDim ℂ (T.algebra h n).X := by
    change fusionFPDim ℂ (P.centerObject h n) = fusionFPDim ℂ (T.centerObject h n)
    rw [P.fpDim,T.fpDim,Subgroup.index_eq_card_div,Subgroup.index_eq_card_div,← st,← su,
      card_stabilizerAt,card_supportAt]
  let := (P.connectedEtale h n).isIso_of_fpDim (T.connectedEtale h n) f.hom dim
  exact ⟨Mon.mkIso' (M := (P.algebra h n).X) (N := (T.algebra h n).X) (asIso f.hom) ≪≫ i.symm⟩

/-- The subgroup-lattice cover relation F ⋖ H characterizes
maximality among non-Lagrangian condensable algebras. -/
theorem subLagrangian_iff_covBy : P.IsSubLagrangian h n ↔ P.F ⋖ P.H := by
  rw [P.subLagrangian_iff h n]
  constructor
  · rintro ⟨ne,no⟩
    exact ⟨lt_of_le_of_ne P.le ne,fun {K} l r =>
      (no K l.le r.le).elim l.ne' r.ne⟩
  · intro cov
    refine ⟨cov.1.ne,fun K le sub => ?_⟩
    by_cases e : K = P.F
    · exact Or.inl e
    · exact Or.inr (Classical.byContradiction fun ne => cov.2 (lt_of_le_of_ne le (Ne.symm e))
        (lt_of_le_of_ne sub ne))

end CatLib.TwistedEtaleDatum
