/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:49:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeToQuotient

/-! # Inclusions after discarding pro-p elements

For an inclusion of profinite groups containing all pro-p elements of
the target, the kernel defining the prime-to-p quotient of the larger
group is already the image of the corresponding kernel in the smaller
group. This is used for the ordering cover of a colored configuration.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology
set_option backward.isDefEq.respectTransparency false

variable {P Q : Type} [Group P] [Group Q] [TopologicalSpace P] [TopologicalSpace Q]
  [IsTopologicalGroup P] [IsTopologicalGroup Q] [CompactSpace P] [CompactSpace Q]
  [T2Space P] [T2Space Q] [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace Q]
  {p : ℕ} {i : P →* Q}

omit [IsTopologicalGroup P] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space P]
    [TotallyDisconnectedSpace P] [TotallyDisconnectedSpace Q] in
theorem Primary.reflect (c : Continuous i) (j : Function.Injective i) {x : P}
    (h : Primary p (i x)) : Primary p x := by
  apply (c.isClosedEmbedding j).isInducing.tendsto_nhds_iff.mpr
  simp only [Function.comp_def,map_one,map_pow]
  exact h

omit [CompactSpace Q] [T2Space P] [TotallyDisconnectedSpace P]
    [TotallyDisconnectedSpace Q] in
theorem wild_le_image (c : Continuous i) (j : Function.Injective i)
    (a : ∀ x : Q, Primary p x → x ∈ i.range) :
    wild Q p ≤ (wild P p).map i := by
  apply Subgroup.topologicalClosure_minimal
  · apply (Subgroup.closure_le _).mpr
    intro y hy
    obtain ⟨x,hx,e⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨b,rfl⟩ := isConj_iff.mp e
    have t := (show Primary p x from hx).conjugate b
    obtain ⟨u,hu⟩ := a _ t
    rw [← hu] at t
    exact ⟨u,Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure
      (Primary.reflect c j t)),hu⟩
  · rw [Subgroup.coe_map]
    exact ((show IsClosed (wild P p : Set P) from inferInstance).isCompact.image c).isClosed

/-- An inclusion containing every primary element stays injective. -/
theorem primeTo_inclusion (hp : p.Prime) (c : Continuous i) (j : Function.Injective i)
    (a : ∀ x : Q, Primary p x → x ∈ i.range) :
    ∃ u : primeToGroup P p →* primeToGroup Q p, Continuous u ∧ Function.Injective u ∧
      ∀ x, u (primeToMap P p x) = primeToMap Q p (i x) := by
  obtain ⟨u,d,h⟩ := (primeToGroup_away hp).factor (s := (primeToMap Q p).comp i)
    (primeToMap_continuous.comp c)
  refine ⟨u,d,?_,h⟩
  apply (injective_iff_map_eq_one u).mpr
  intro x
  obtain ⟨x,rfl⟩ := primeToMap_surjective x
  rw [h,MonoidHom.comp_apply]
  intro hx
  have hx' : i x ∈ wild Q p := (QuotientGroup.eq_one_iff _).mp hx
  obtain ⟨y,hy,e⟩ := wild_le_image c j a hx'
  exact (QuotientGroup.eq_one_iff _).mpr (j e ▸ hy)

end CatLib.Frobenius.External.Companion
