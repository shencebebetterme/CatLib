/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:17:46 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.FusionRule
public import CatLib.GroupTheory.CosetPairs

/-! # Grouping the equivariant fusion rule by double cosets

The summation in Burciu–Natale (3.6) first fixes the double coset of
`t⁻¹ * s`, then runs through the orbits of `G_U` in this fiber for which
`U ⟶ T t Y ⊗ T s Z` is nonzero.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory InertiaIsos
open scoped Classical
attribute [local instance] Fintype.ofFinite CosetPair.finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
section Rule
variable (k : Type u) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category.{u} C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
  [∀ g : G, (act C g).Linear k] [MonoidalCategory C] [MonoidalGroupAction G C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {U V W Y Z : C} [Simple U] [Simple V] [Simple W] [Simple Y] [Simple Z]
  {A B D : EquivariantObject G C}

/-- An absent three-point channel contributes no intertwiners. -/
theorem fusionIntertwiners_zero (A B D : EquivariantObject G C) (u : InertiaIsos G U)
    (v : InertiaIsos G V) (w : InertiaIsos G W) [Subsingleton (U ⟶ V ⊗ W)] :
    Module.finrank k (FusionIntertwiners k A B D u v w) = 0 := by
  have : Subsingleton (Semisimple.TensorChannel k U B.obj D.obj V W) := by
    unfold Semisimple.TensorChannel
    infer_instance
  suffices Subsingleton (FusionIntertwiners k A B D u v w) by
    exact Module.finrank_zero_of_subsingleton
  refine ⟨fun a b => ProjectiveRep.hom_ext ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact this.elim _ _

variable [Finite G] [Simple A] [Simple B] [Simple D]
    {f : U ⟶ A.obj} {p : Y ⟶ B.obj} {q : Z ⟶ D.obj}
    (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)

include hf hp hq in
/-- Theorem 3.9, in the double-coset order of (3.6). The hypotheses on
the three constituents are simply nonzero arrows into the carriers. -/
theorem fusion_doubleCoset (u : InertiaIsos G U)
    (v : ∀ i : G ⧸ simpleStabilizer G Y, InertiaIsos G (orbitLabel Y i))
    (w : ∀ j : G ⧸ simpleStabilizer G Z, InertiaIsos G (orbitLabel Z j)) :
    Module.finrank k (A ⟶ B ⊗ D) =
      ∑ d : DoubleCoset.Quotient (simpleStabilizer G Y : Set G) (simpleStabilizer G Z),
        ∑ o : FusionOrbits G U Y Z with
            CosetPair.orbitRelative (simpleStabilizer G U) o = d ∧
            Nontrivial (U ⟶ orbitLabel Y o.out.1 ⊗ orbitLabel Z o.out.2),
          Module.finrank k (FusionIntertwiners k A B D u (v o.out.1) (w o.out.2)) := by
  rw [fusion_multiplicity k (A := A) (B := B) (D := D) hp hq u v w hf]
  let m (o : FusionOrbits G U Y Z) := Module.finrank k
    (FusionIntertwiners k A B D u (v o.out.1) (w o.out.2))
  refine (Finset.sum_fiberwise Finset.univ (CosetPair.orbitRelative (simpleStabilizer G U))
    m).symm.trans ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.filter_filter]
  symm
  apply Finset.sum_filter_of_ne
  intro o _ h
  by_contra h0
  have := not_nontrivial_iff_subsingleton.mp h0
  exact h (fusionIntertwiners_zero k A B D u (v o.out.1) (w o.out.2))

include hf hp hq in
/-- Corollary 3.11. A simple object occurs exactly when one pair of
cosets has a nonzero three-point space and a positive local multiplicity.
The pair need not have been chosen as an orbit representative. -/
theorem constituent_iff_channel (u : InertiaIsos G U)
    (v : ∀ i : G ⧸ simpleStabilizer G Y, InertiaIsos G (orbitLabel Y i))
    (w : ∀ j : G ⧸ simpleStabilizer G Z, InertiaIsos G (orbitLabel Z j)) :
    (∃ r : A ⟶ B ⊗ D, Mono r) ↔
      ∃ i : LabelPairs G Y Z, Nontrivial (U ⟶ orbitLabel Y i.1 ⊗ orbitLabel Z i.2) ∧
        0 < Module.finrank k (FusionIntertwiners k A B D u (v i.1) (w i.2)) := by
  have mono : (∃ r : A ⟶ B ⊗ D, Mono r) ↔ Nontrivial (A ⟶ B ⊗ D) := by
    rw [nontrivial_iff_exists_ne 0]
    exact ⟨fun ⟨r, _⟩ => ⟨r, fun h => Simple.not_isZero A (Limits.IsZero.of_mono_eq_zero r h)⟩,
      fun ⟨r, hr⟩ => ⟨r, mono_of_nonzero_from_simple hr⟩⟩
  let X := StabilizerLift.projectiveMultiplicity (u.lifts k) (u.lifts_one k) A
  let e := (StabilizerLift.projectiveHomEquiv (u.lifts k) (u.lifts_one k) (Y := A) hf
    (B ⊗ D)).trans (ProjectiveRep.homInvariantsEquiv _ _)
  have h := ProjectiveRep.permutes_conjugation X _ _
    (permutes_channels k (B := B) (D := D) hp hq u)
  refine (mono.trans e.toEquiv.nontrivial_congr).trans (h.nontrivial_invariants_iff.trans ?_)
  apply exists_congr
  intro i
  refine (channelHomEquiv k (B := B) (D := D) hp hq u A i (v i.1) (w i.2)).toEquiv.nontrivial_congr.trans ?_
  rw [Module.finrank_pos_iff]
  refine ⟨fun nz => ⟨?_, nz⟩, And.right⟩
  by_contra h0
  have := not_nontrivial_iff_subsingleton.mp h0
  exact (Module.finrank_pos_iff (R := k) |>.mpr nz).ne'
    (fusionIntertwiners_zero k A B D u (v i.1) (w i.2))

end Rule

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Category* C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
include k in
/-- A choice of the simple constituent required in (3.6) always exists.
The finite-length hypothesis already gives a simple subobject. -/
theorem exists_constituent (A : EquivariantObject G C) [Simple A] :
    ∃ (X : C) (_ : Simple X) (a : X ⟶ A.obj), a ≠ 0 := by
  have nz : ¬ Limits.IsZero A.obj := fun z =>
    id_nonzero A (EquivariantObject.Hom.ext (z.eq_of_src _ _))
  obtain ⟨X, hX, a, ha⟩ := (LocallyFinite.finite_length (k := k) A.obj).exists_simple_mono nz
  exact ⟨X, hX, a, fun h => Simple.not_isZero X (Limits.IsZero.of_mono_eq_zero a h)⟩

end CatLib.CategoricalGroupAction
