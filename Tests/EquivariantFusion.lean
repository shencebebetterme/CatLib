/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:23:41 +08:00
-/
import papers.P2019_Burciu_Natale_FusionRulesOfEquivariantizations.Main

/-! # The general equivariant fusion rule on simple objects -/

open CatLib CategoryTheory MonoidalCategory CategoricalGroupAction
open scoped Classical
attribute [local instance] Fintype.ofFinite CosetPair.finite Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C G : Type*} [Category.{u} C]
    [Group G] [Finite G] [CategoricalGroupAction G C] [FusionCategory k C]
    [TensorGroupAction k G C]
    (A B D : EquivariantObject G C) [Simple A] [Simple B] [Simple D]

-- Start with three simple objects alone. Choose the constituents and all
-- comparison maps internally. The characteristic can be arbitrary.
example : ∃ (U Y Z : C) (_ : Simple U) (_ : Simple Y) (_ : Simple Z),
    (∃ f : U ⟶ A.obj, f ≠ 0) ∧ (∃ p : Y ⟶ B.obj, p ≠ 0) ∧ (∃ q : Z ⟶ D.obj, q ≠ 0) ∧
    Module.finrank k (A ⟶ B ⊗ D) =
      ∑ o : FusionOrbits G U Y Z, Module.finrank k (FusionIntertwiners k A B D
        (InertiaIsos.choose G U) (InertiaIsos.choose G (orbitLabel Y o.out.1))
          (InertiaIsos.choose G (orbitLabel Z o.out.2))) := by
  obtain ⟨U, su, f, hf⟩ := exists_constituent k A
  obtain ⟨Y, sy, p, hp⟩ := exists_constituent k B
  obtain ⟨Z, sz, q, hq⟩ := exists_constituent k D
  refine ⟨U, Y, Z, su, sy, sz, ⟨f, hf⟩, ⟨p, hp⟩, ⟨q, hq⟩, ?_⟩
  exact fusion_multiplicity k (A := A) (B := B) (D := D) hp hq
    (InertiaIsos.choose G U) (fun _ => InertiaIsos.choose G _) (fun _ => InertiaIsos.choose G _) hf

variable {U Y Z : C} [Simple U] [Simple Y] [Simple Z]
    {f : U ⟶ A.obj} {p : Y ⟶ B.obj} {q : Z ⟶ D.obj}
    (u : InertiaIsos G U)
    (v : ∀ i : G ⧸ simpleStabilizer G Y, InertiaIsos G (orbitLabel Y i))
    (w : ∀ j : G ⧸ simpleStabilizer G Z, InertiaIsos G (orbitLabel Z j))

-- Arbitrarily prescribed local intertwiners lift to one equivariant arrow.
example (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (L : ∀ o : FusionOrbits G U Y Z, FusionIntertwiners k A B D u (v o.out.1) (w o.out.2)) :
    ∃ r : A ⟶ B ⊗ D, ∀ (o : FusionOrbits G U Y Z) (x : U ⟶ A.obj),
      (channelExpansion k (B := B) (D := D) hp hq U).symm (x ≫ r.hom) o.out =
        (L o).hom.hom x := by
  obtain ⟨r, rfl⟩ := (fusionHomEquiv k (A := A) (B := B) (D := D) hp hq u v w hf).surjective L
  exact ⟨r, fun _ _ => rfl⟩

-- Equation (3.6), grouping the orbits by double coset.
example (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    Module.finrank k (A ⟶ B ⊗ D) =
      ∑ d : DoubleCoset.Quotient (simpleStabilizer G Y : Set G) (simpleStabilizer G Z),
        ∑ o : FusionOrbits G U Y Z with
          CosetPair.orbitRelative (simpleStabilizer G U) o = d ∧
            Nontrivial (U ⟶ orbitLabel Y o.out.1 ⊗ orbitLabel Z o.out.2),
            Module.finrank k (FusionIntertwiners k A B D u (v o.out.1) (w o.out.2)) :=
  fusion_doubleCoset k (A := A) (B := B) (D := D) hf hp hq u v w

-- Corollary 3.4 splits the tensor product inside the equivariant category.
include k in
example (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ M : DoubleCoset.Quotient (simpleStabilizer G Y : Set G) (simpleStabilizer G Z) →
      EquivariantObject G C, Nonempty (B ⊗ D ≅ ⨁ M) := by
  obtain ⟨M, e, _⟩ := doubleCoset_decomposition k (B := B) (D := D) hp hq
  exact ⟨M, ⟨e⟩⟩

#print axioms exists_biproduct_of_projections
#print axioms PermutedSummands.intertwiningEquiv
#print axioms ProjectiveRep.tensorWithFactor
#print axioms ProjectiveRep.localHomEquiv
#print axioms InertiaIsos.choose
#print axioms fusionIntertwiners_zero
#print axioms exists_constituent
#print axioms CosetPair.relative_eq_iff
#print axioms CosetPair.orbitEquiv
#print axioms CategoricalGroupAction.orbitLabel_supports
#print axioms CategoricalGroupAction.smul_pair_iff
#print axioms CategoricalGroupAction.comp_orbitProjection
#print axioms CategoricalGroupAction.doubleCoset_decomposition
#print axioms Semisimple.tensorSewEquiv
#print axioms CategoricalGroupAction.transportFusion_apply
#print axioms CategoricalGroupAction.transport_tensorEval
#print axioms CategoricalGroupAction.InertiaIsos.mul_inv
#print axioms CategoricalGroupAction.InertiaIsos.mul_hom
#print axioms CategoricalGroupAction.InertiaIsos.fusionOperator_mul
#print axioms CategoricalGroupAction.InertiaIsos.fusionRepresentation
#print axioms CategoricalGroupAction.InertiaIsos.channelRepresentation_apply
#print axioms CategoricalGroupAction.permutes_channels
#print axioms PermutedSummands.invariantsEquiv
#print axioms ProjectiveRep.orbitHomEquiv
#print axioms CategoricalGroupAction.channelHomEquiv
#print axioms CategoricalGroupAction.fusionHomEquiv
#print axioms CategoricalGroupAction.fusionHomEquiv_apply
#print axioms CategoricalGroupAction.fusion_multiplicity
#print axioms CategoricalGroupAction.fusion_doubleCoset

-- A nonzero local intertwiner at any specified pair suffices.
example (hf : f ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (i : LabelPairs G Y Z)
    (h : Nontrivial (U ⟶ orbitLabel Y i.1 ⊗ orbitLabel Z i.2))
    (L : FusionIntertwiners k A B D u (v i.1) (w i.2)) (nz : L ≠ 0) :
    ∃ r : A ⟶ B ⊗ D, Mono r :=
  (constituent_iff_channel k (A := A) (B := B) (D := D) hf hp hq u v w).mpr
    ⟨i, h, Module.finrank_pos_iff.mpr ⟨L, 0, nz⟩⟩

#print axioms PermutedSummands.Permutes.nontrivial_invariants_iff
#print axioms constituent_iff_channel
