/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:58:55 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.DiscreteOrbit
public import CatLib.RepresentationTheory.PartitionDiagram.LongCycle
public import CatLib.CategoryTheory.Linear.TraceDifference

/-! # A morphism without a cokernel in Deligne's category

For the all-distinct orbit u on n+1 vertices, precomposition with u
vanishes on maps back to the empty row. With a sufficiently long row
as target, the distinct-color cycle acts with trace one on the image
of precomposition. A cokernel would represent the kernel in both cases,
contradicting the long-cycle trace identity.

This gives the nonabelianness assertion of EGNO 9.12.5(iii) without a
description of the blocks. No assumption on the characteristic is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k} {D Y : Row t}

private theorem trace_empty (Z : DeligneRep t) :
    LinearMap.trace k _ (Linear.rightComp k Z (𝟙 ((rows t).obj (empty t)))) =
      (Module.finrank k (Z ⟶ (rows t).obj (empty t)) : k) := by
  have h : Linear.rightComp k Z (𝟙 ((rows t).obj (empty t))) = LinearMap.id := by
    apply LinearMap.ext
    intro f
    exact Category.comp_id f
  rw [h, LinearMap.trace_id]

theorem trace_cokernel_empty (u : empty t ⟶ D) [HasCokernel ((rows t).map u)]
    (h : ∀ f : D ⟶ empty t, u ≫ f = 0) :
    LinearMap.trace k _ (Linear.rightComp k ((rows t).obj D) (𝟙 ((rows t).obj (empty t)))) =
    LinearMap.trace k _ (Linear.rightComp k (cokernel ((rows t).map u))
      (𝟙 ((rows t).obj (empty t)))) := by
  let q := (rows t).map u
  let i := Linear.leftComp k ((rows t).obj (empty t)) (cokernel.π q)
  have bij : Function.Bijective i := by
    refine ⟨fun _ _ e => (cancel_epi (cokernel.π q)).mp e, fun f => ?_⟩
    obtain ⟨g,rfl⟩ := (rows t).map_surjective f
    have z : q ≫ (rows t).map g = 0 := by
      rw [show q = _ from rfl, ← Functor.map_comp, h g, Functor.map_zero]
    exact ⟨cokernel.desc q _ z, cokernel.π_desc q _ z⟩
  rw [trace_empty, trace_empty, (LinearEquiv.ofBijective i bij).finrank_eq]

theorem trace_cokernel_cycle (u : empty t ⟶ D) [HasCokernel ((rows t).map u)]
    (hu : coeff ⊥ u = 1) (e : D ↪ Y) (σ : Equiv.Perm Y) :
    LinearMap.trace k _ (Linear.rightComp k ((rows t).obj D) ((rows t).map (testCycle σ))) -
    LinearMap.trace k _ (Linear.rightComp k (cokernel ((rows t).map u))
      ((rows t).map (testCycle σ))) = 1 := by
  let q := (rows t).map u
  let W := (rows t).obj Y
  let i := Linear.leftComp k W (cokernel.π q)
  let L := coeff ⊥ ∘ₗ (rowEquiv (empty t) Y).symm.toLinearMap ∘ₗ Linear.leftComp k W q
  let v := (rows t).map (diagram (wire e) ≫ testCycle σ)
  have val (f : D ⟶ Y) : L ((rows t).map f) = coeff ⊥ (u ≫ f) := by
    change coeff ⊥ ((rowEquiv (empty t) Y).symm ((rows t).map u ≫ (rows t).map f)) = _
    rw [← Functor.map_comp]
    exact congrArg (coeff ⊥) ((rowEquiv _ _).symm_apply_apply _)
  have hit : u ≫ diagram (wire e) ≫ testCycle σ = independent Y ≫ distinct Y := by
    rw [← Category.assoc, cycle_from_empty, coeff_wire, hu, one_smul]
  have one : L v = 1 := by
    rw [val, hit, coeff_independent_distinct]
  refine (trace_sub_of_rank_one_quotient i (fun _ _ h => (cancel_epi (cokernel.π q)).mp h)
    _ _ (fun f => Category.assoc (cokernel.π q) f ((rows t).map (testCycle σ))) L ?_ v ?_).trans one
  · intro f
    change coeff ⊥ ((rowEquiv (empty t) Y).symm (q ≫ cokernel.π q ≫ f)) = 0
    rw [← Category.assoc, cokernel.condition, zero_comp, map_zero, map_zero]
  · intro x
    obtain ⟨f,rfl⟩ := (rows t).map_surjective x
    have z : q ≫ ((rows t).map f ≫ (rows t).map (testCycle σ) - L ((rows t).map f) • v) = 0 := by
      change (rows t).map u ≫ ((rows t).map f ≫ (rows t).map (testCycle σ) -
        L ((rows t).map f) • (rows t).map (diagram (wire e) ≫ testCycle σ)) = 0
      rw [Preadditive.comp_sub, Linear.comp_smul, val, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp, hit, ← Category.assoc, cycle_from_empty, Functor.map_smul, sub_self]
    exact ⟨cokernel.desc q _ z, cokernel.π_desc q _ z⟩

/-- A concrete failure of finite colimits, already on the embedded rows. -/
theorem no_cokernel (n : ℕ) (X : Row (n:k)) (long : n < Fintype.card X) :
    ¬ HasCokernel ((rows (n:k)).map (X := empty (n:k)) (Y := X) (orbit k ⊥)) := by
  classical
  intro h
  let u : empty (n:k) ⟶ X := orbit k ⊥
  let A := (rows (n:k)).obj X
  let B := cokernel ((rows (n:k)).map u)
  let m := max (Fintype.card X) (max (bound A) (bound B))
  let R : Row (n:k) := ⟨Fin (m+1)⟩
  have size : Fintype.card R = m+1 := Fintype.card_fin _
  let σ : Equiv.Perm R := finRotate (m+1)
  have cycle : Transitive σ := transitive_finRotate m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card R by rw [size]; unfold m; omega)
  have hu : coeff ⊥ u = 1 := by
    rw [discrete_coeff]
    exact (congrFun (pattern_orbit k (⊥ : Setoid (empty (n:k) ⊕ X))) ⊥).trans (Pi.single_eq_same _ _)
  have diff := trace_cokernel_cycle u hu e σ
  rw [trace_long_cycle A σ cycle (by rw [size]; unfold m; omega),
    trace_long_cycle B σ cycle (by rw [size]; unfold m; omega),
    trace_cokernel_empty u (discrete_pairing n X long), sub_self] at diff
  exact zero_ne_one diff

/-- EGNO 9.12.5(iii). The additive Karoubi envelope at t = n is not abelian. -/
theorem not_abelian (k : Type) [Field k] (n : ℕ) :
    ¬ Nonempty (Abelian (DeligneRep (n:k))) := by
  rintro ⟨a⟩
  let X : Row (n:k) := ⟨Fin (n+1)⟩
  apply no_cokernel n X (by change n < Fintype.card (Fin (n+1)); simp)
  infer_instance

end CatLib.PartitionDiagram
