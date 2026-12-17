/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:22:18 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeIsolation
public import CatLib.Modular.WZW.MinusculeMultiplicity

/-! # Ratios of dimensions along multiplicity-one edges

The leading coefficient bound makes the decomposition multiplicity-free.
A vanishing difference on an interior edge then gives an actual inclusion
and equality of the ratios of the pivotal and Weyl dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Limits Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (hk : 1 ≤ k)

private theorem closed_degree (x y : Weight t (k+1)) (e : x.closedModule hk ≅ y.closedModule hk) :
    ∃ i, (y.closedModule hk).obj.p.degree i = x.degree := by
  have ne : e.hom.hom.val.hom.hom (x.closedVector hk) ≠ 0 := by
    intro h
    have he : e.inv.hom.val.hom.hom (e.hom.hom.val.hom.hom (x.closedVector hk)) =
        x.closedVector hk :=
      congrArg (fun g : x.closedModule hk ⟶ x.closedModule hk =>
        g.hom.val.hom.hom (x.closedVector hk)) e.hom_inv_id
    rw [h, map_zero] at he
    exact (x.closedVector_highest hk).ne_zero he.symm
  exact degree_of_proj _ ((x.closedVector_highest hk).map e.hom.hom ne).proj ne

theorem closed_label_eq (x y : Weight t (k+1)) (g : x.closedModule hk ⟶ y.closedModule hk)
    (hg : g ≠ 0) : x = y := by
  let := isIso_of_hom_simple hg
  obtain ⟨i,hi⟩ := closed_degree hk x y (asIso g)
  obtain ⟨j,hj⟩ := closed_degree hk y x (asIso g).symm
  have le := (x.closed_top hk).le j
  rw [hj] at le
  exact Weight.degree_injective (hi.symm.trans ((y.closed_top hk).2 i (by rw [hi]; exact le)))

variable (a b : Weight t k) {m : ℕ} (f : Fin m → Weight t (k+1))
  (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).closedModule hk)

/-- A uniform bound on each possible highest line in a tensor product. -/
def MultiplicityFree (hk : 1 ≤ k) (b : Weight t k) : Prop :=
  ∀ (a : Weight t k) (c : Weight t (k+1)),
    Module.finrank ℂ (c.closedModule hk ⟶ a.integrableModule ⊗ b.integrableModule) ≤ 1

theorem multiplicityFree_minuscule (hb : b.IsMinuscule) : MultiplicityFree hk b :=
  fun a => Weight.minuscule_multiplicity hk a b hb

include e

theorem occurs_of_nonzero (c : Weight t k)
    (g : c.integrableModule ⟶ a.integrableModule ⊗ b.integrableModule) (hg : g ≠ 0) :
    ∃ i, f i = closedLabel c := by
  by_contra! h
  apply hg
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro i
  rw [Limits.zero_comp, Limits.zero_comp]
  by_contra hi
  exact h i (closed_label_eq hk (closedLabel c) (f i) _ hi).symm

theorem injective_of_multiplicity (hb : MultiplicityFree hk b) : Function.Injective f := by
  intro i j hij
  by_contra ne
  let V := fun i => (f i).closedModule hk
  let d : V i ≅ V j := eqToIso (congrArg (fun x : Weight t (k+1) => x.closedModule hk) hij)
  have nz := closed_inclusion_ne_zero hk a b f e i
  have he : Module.finrank ℂ (V i ⟶ a.integrableModule ⊗ b.integrableModule) = 1 :=
    le_antisymm (hb a (f i))
      (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,nz⟩)
  obtain ⟨r,hr⟩ := exists_smul_eq_of_finrank_eq_one he nz (d.hom ≫ biproduct.ι V j ≫ e.inv)
  have hy := hr =≫ e.hom ≫ biproduct.π V j
  change (r • (biproduct.ι V i ≫ e.inv)) ≫ _ = _ at hy
  simp only [Linear.smul_comp, Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_ne V ne,
    smul_zero, biproduct.ι_π_self, Category.comp_id] at hy
  exact id_nonzero (V i) (by rw [← d.hom_inv_id, ← hy, Limits.zero_comp])

theorem minuscule_injective (hb : b.IsMinuscule) : Function.Injective f :=
  injective_of_multiplicity hk a b f e (multiplicityFree_minuscule hk b hb)

theorem probeDifference_ratio (hb : MultiplicityFree hk b) (c : Weight t k)
    (hv : t.verlinde k b a c = 1) (hi : ∃ i, f i = closedLabel c) :
    probeDifference hk a b f (closedLabel c) = 0 ↔
      (a.qdim : ℂ) * t.probeValue k c.integrableModule 0 =
        t.probeValue k a.integrableModule 0 * (c.qdim : ℂ) := by
  obtain ⟨i,hi⟩ := hi
  rw [probeDifference_interior, hv, one_mul, sub_eq_zero,
    sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
      ite_eq_right (fun h => hj (injective_of_multiplicity hk a b f e hb (h.trans hi.symm)))),
    ite_eq_left hi, hi]
  rfl

theorem ratio_of_probeDifference (hb : MultiplicityFree hk b) (c : Weight t k)
    (hv : t.verlinde k b a c = 1) (hz : probeDifference hk a b f (closedLabel c) = 0) :
    (a.qdim : ℂ) * t.probeValue k c.integrableModule 0 =
      t.probeValue k a.integrableModule 0 * (c.qdim : ℂ) :=
  (probeDifference_ratio hk a b f e hb c hv
    (occurs_of_probeDifference hk a b f c (hv ▸ one_ne_zero) hz)).mp hz

end CatLib.WZW.DynkinType
