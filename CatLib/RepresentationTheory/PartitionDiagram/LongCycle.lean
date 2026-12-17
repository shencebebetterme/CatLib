/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:55:07 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.CycleTrace

/-! # The long cycle after additive and idempotent completion

Trace cyclicity reduces any retract of a finite sum to its diagonal
components. Consequently the trace identity for short rows applies to
every fixed object of the interpolation category for all large lengths.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k}

instance rowsFull : (rows t).Full := by unfold rows; infer_instance
instance rowsFaithful : (rows t).Faithful := by unfold rows; infer_instance
instance rowsAdditive : (rows t).Additive := by unfold rows; infer_instance
instance rowsLinear : (rows t).Linear k where
  map_smul _ _ := rfl

/-- The linear hom equivalence for two rows. -/
def rowEquiv (X Y : Row t) : (X ⟶ Y) ≃ₗ[k] ((rows t).obj X ⟶ (rows t).obj Y) :=
  LinearEquiv.ofBijective ((rows t).mapLinearMap k)
    ⟨(rows t).map_injective, (rows t).map_surjective⟩

theorem trace_on_rows {X Y : Row t} (p : X ⟶ X) (q : Y ⟶ Y) :
    LinearMap.trace k _ (act k ((rows t).map p) ((rows t).map q)) =
      LinearMap.trace k _ (act k p q) := by
  have eq : act k ((rows t).map p) ((rows t).map q) = (rowEquiv X Y).conj (act k p q) := by
    apply LinearMap.ext
    intro f
    obtain ⟨g,rfl⟩ := (rowEquiv X Y).surjective f
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (rows t).map p ≫ (rows t).map g ≫ (rows t).map q = (rows t).map (p ≫ g ≫ q)
    simp only [Functor.map_comp]
  rw [eq, LinearMap.trace_conj']

/-- Trace on the hom space out of a finite retract. -/
theorem trace_retract {Z W : DeligneRep t} {ι : Type} [Fintype ι] {V : ι → DeligneRep t}
    (p : ∀ i, Z ⟶ V i) (s : ∀ i, V i ⟶ Z) (h : ∑ i, p i ≫ s i = 𝟙 Z) (q : W ⟶ W) :
    LinearMap.trace k _ (Linear.rightComp k Z q) =
      ∑ i, LinearMap.trace k _ (act k (s i ≫ p i) q) := by
  let a (i : ι) := Linear.leftComp k W (s i)
  let b (i : ι) := Linear.leftComp k W (p i) ∘ₗ Linear.rightComp k (V i) q
  have eq : Linear.rightComp k Z q = ∑ i, b i ∘ₗ a i := by
    apply LinearMap.ext
    intro f
    rw [LinearMap.sum_apply]
    change f ≫ q = ∑ i, p i ≫ (s i ≫ f) ≫ q
    simp only [← Category.assoc, ← Preadditive.sum_comp, h, Category.id_comp]
  rw [eq, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro f
  change s i ≫ p i ≫ f ≫ q = (s i ≫ p i) ≫ f ≫ q
  rw [Category.assoc]

theorem trace_short_source {X Y : Row t} (σ : Equiv.Perm Y) (cycle : Transitive σ)
    (short : Fintype.card X < Fintype.card Y)
    (p : (rows t).obj X ⟶ (rows t).obj X) :
    LinearMap.trace k _ (act k p ((rows t).map (testCycle σ))) =
      LinearMap.trace k _ (act k p (𝟙 ((rows t).obj (empty t)))) := by
  obtain ⟨u,rfl⟩ := (rows t).map_surjective p
  rw [← (rows t).map_id, trace_on_rows, trace_on_rows, trace_short_row σ cycle short]

/-- A uniform bound on the lengths of the rows in a presentation. -/
def bound (Z : DeligneRep t) : ℕ := Finset.univ.sup fun i => Fintype.card (Z.X.X i)

theorem trace_long_cycle (Z : DeligneRep t) {Y : Row t} (σ : Equiv.Perm Y)
    (cycle : Transitive σ) (large : bound Z < Fintype.card Y) :
    LinearMap.trace k _ (Linear.rightComp k Z ((rows t).map (testCycle σ))) =
      LinearMap.trace k _ (Linear.rightComp k Z (𝟙 ((rows t).obj (empty t)))) := by
  let V := fun i => (rows t).obj (Z.X.X i)
  let e : (toKaroubi (Mat_ (Row t))).obj Z.X ≅ ⨁ V := Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Row t))) Z.X
  let p (i : Z.X.ι) : Z ⟶ V i := Z.retract.i ≫ e.hom ≫ biproduct.π V i
  let s (i : Z.X.ι) : V i ⟶ Z := biproduct.ι V i ≫ e.inv ≫ Z.retract.r
  have h : ∑ i, p i ≫ s i = 𝟙 Z := by
    simp only [p, s, Category.assoc, ← Preadditive.comp_sum]
    have aux : (∑ i, biproduct.π V i ≫ biproduct.ι V i ≫ e.inv ≫ Z.retract.r) =
        (∑ i, biproduct.π V i ≫ biproduct.ι V i) ≫ e.inv ≫ Z.retract.r := by
      simp only [Preadditive.sum_comp, Category.assoc]
    rw [aux, biproduct.total, Category.id_comp, e.hom_inv_id_assoc,
      Z.retract.retract]
  rw [trace_retract p s h, trace_retract p s h]
  apply Finset.sum_congr rfl
  intro i hi
  exact trace_short_source (X := Z.X.X i) σ cycle
    (lt_of_le_of_lt (Finset.le_sup (f := fun j => Fintype.card (Z.X.X j)) hi) large) _

end CatLib.PartitionDiagram
