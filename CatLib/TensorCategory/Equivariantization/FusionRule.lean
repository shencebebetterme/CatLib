/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:14:59 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.FusionOperator
public import CatLib.TensorCategory.Equivariantization.OrbitLabels
public import CatLib.RepresentationTheory.Projective.OrbitReciprocity

/-! # The general fusion rule of an equivariantization

Burciu–Natale, Theorem 3.9. Choose a constituent of each of the three
simple equivariant objects. Section 2 identifies equivariant arrows with
projective intertwiners on the first constituent. The tensor channels of
the other two objects are permuted by its inertia group. Restriction to
one channel in each orbit is a linear equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory MonoidalCategory Semisimple PermutedSummands StabilizerLift InertiaIsos
open scoped Classical
attribute [local instance] Fintype.ofFinite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Category.{u} C]
  [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
  [∀ g : G, (act C g).Linear k] [MonoidalCategory C] [MonoidalGroupAction G C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {U V W Y Z : C} [Simple U] [Simple V] [Simple W] [Simple Y] [Simple Z]
  {A B D : EquivariantObject G C}

/-- The local term in (3.6) for labels `V = T t Y` and `W = T s Z`,
before taking dimensions. Both sides are projective representations of
`T = G_U ⊓ G_V ⊓ G_W` with multiplier `αU` restricted to `T`. -/
abbrev FusionIntertwiners (A B D : EquivariantObject G C)
    (u : InertiaIsos G U) (v : InertiaIsos G V) (w : InertiaIsos G W) :=
  let T := tripleStabilizer G U V W
  let hu : T ≤ simpleStabilizer G U := inf_le_left
  let hv : T ≤ simpleStabilizer G V := le_trans inf_le_right inf_le_left
  let hw : T ≤ simpleStabilizer G W := le_trans inf_le_right inf_le_right
  u.restrictedMultiplicity k hu A ⟶ channelRepresentation k u v w hu hv hw B D

variable [Finite G] [Simple B] [Simple D]
    {f : U ⟶ A.obj} {p : Y ⟶ B.obj} {q : Z ⟶ D.obj}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (u : InertiaIsos G U)

/-- Evaluation indexed by the left cosets of the two inertia groups. -/
def channelExpansion (U : C) :
    (∀ i : LabelPairs G Y Z, TensorChannel k U B.obj D.obj
      (orbitLabel Y i.1) (orbitLabel Z i.2)) ≃ₗ[k] (U ⟶ (B ⊗ D).obj) :=
  tensorSewEquiv k U (orbitLabel_supports k (B := B) hp) (orbitLabel_supports k (B := D) hq)

omit [∀ g : G, (act C g).Linear k] [Simple U] in
theorem channelExpansion_inclusion (i : LabelPairs G Y Z)
    (x : TensorChannel k U B.obj D.obj (orbitLabel Y i.1) (orbitLabel Z i.2)) :
    inclusion (channelExpansion k (B := B) (D := D) hp hq U) i x =
      tensorEval k U B.obj D.obj (orbitLabel Y i.1) (orbitLabel Z i.2) x :=
  by
    let : DecidableEq (LabelPairs G Y Z) := Classical.typeDecidableEq _
    exact tensorSewEquiv_single k (orbitLabel_supports k (B := B) hp)
      (orbitLabel_supports k (B := D) hq) i x

/-- Lemma 3.5. The action on the output multiplicity space permutes
the channels by simultaneous left translation. -/
theorem permutes_channels : ProjectiveRep.PermutesSummands
    (projectiveMultiplicity (u.lifts k) (u.lifts_one k) (B ⊗ D))
    (channelExpansion k (B := B) (D := D) hp hq U) := by
  intro g i x
  let a := u.lifts k g
  let v := orbitLabelMove g.val i.1
  let w := orbitLabelMove g.val i.2
  refine ⟨transportChannel k B D a v w x, ?_⟩
  erw [channelExpansion_inclusion, channelExpansion_inclusion]
  exact transport_tensorEval k B D a v w x

/-- The action on one fixed channel is the tensor action of Proposition
3.6. The choice of the three systems of isomorphisms is arbitrary. -/
def channelHomEquiv (A : EquivariantObject G C) (i : LabelPairs G Y Z)
    (v : InertiaIsos G (orbitLabel Y i.1)) (w : InertiaIsos G (orbitLabel Z i.2)) :
    ProjectiveRep.localHom (projectiveMultiplicity (u.lifts k) (u.lifts_one k) A)
      (projectiveMultiplicity (u.lifts k) (u.lifts_one k) (B ⊗ D))
      (channelExpansion k (B := B) (D := D) hp hq U) i ≃ₗ[k]
    FusionIntertwiners k A B D u v w := by
  let T := tripleStabilizer G U (orbitLabel Y i.1) (orbitLabel Z i.2)
  have hu : T ≤ simpleStabilizer G U := inf_le_left
  have hv : T ≤ simpleStabilizer G (orbitLabel Y i.1) := le_trans inf_le_right inf_le_left
  have hw : T ≤ simpleStabilizer G (orbitLabel Z i.2) := le_trans inf_le_right inf_le_right
  refine ProjectiveRep.localHomEquiv
    (projectiveMultiplicity (u.lifts k) (u.lifts_one k) A)
    (projectiveMultiplicity (u.lifts k) (u.lifts_one k) (B ⊗ D))
    (channelExpansion k (B := B) (D := D) hp hq U) i (Subgroup.inclusion hu) ?_
    (channelRepresentation k u v w hu hv hw B D) (LinearEquiv.refl k _) ?_
  · intro g
    rw [smul_pair_iff]
    exact ⟨fun h => ⟨⟨g.val, h⟩, rfl⟩, by rintro ⟨t, rfl⟩; exact t.property⟩
  · intro g x
    erw [channelExpansion_inclusion, channelExpansion_inclusion]
    exact transport_tensorEval k B D (u.lifts k (Subgroup.inclusion hu g))
      (v.c (Subgroup.inclusion hv g)) (w.c (Subgroup.inclusion hw g)) x

variable [Simple A]
  (v : ∀ i : G ⧸ simpleStabilizer G Y, InertiaIsos G (orbitLabel Y i))
  (w : ∀ j : G ⧸ simpleStabilizer G Z, InertiaIsos G (orbitLabel Z j))

/-- Theorem 3.9 at the level of Hom spaces. Project an equivariant arrow
to the tensor channel at each orbit representative. -/
def fusionHomEquiv (hf : f ≠ 0) :
    (A ⟶ B ⊗ D) ≃ₗ[k] (∀ o : FusionOrbits G U Y Z,
      FusionIntertwiners k A B D u (v o.out.1) (w o.out.2)) :=
  (projectiveHomEquiv (u.lifts k) (u.lifts_one k) (Y := A) hf (B ⊗ D)).trans <|
    (ProjectiveRep.orbitHomEquiv _ _ _ (permutes_channels k (B := B) (D := D) hp hq u)).trans <|
      LinearEquiv.piCongrRight fun o =>
        channelHomEquiv k (B := B) (D := D) hp hq u A o.out (v o.out.1) (w o.out.2)

/-- The map takes the specified component of postcomposition, with no
multiplicity bases or noncanonical vector-space identifications. -/
@[simp] theorem fusionHomEquiv_apply (hf : f ≠ 0) (r : A ⟶ B ⊗ D)
    (o : FusionOrbits G U Y Z) (x : U ⟶ A.obj) :
    (fusionHomEquiv k (A := A) (B := B) (D := D) hp hq u v w hf r o).hom.hom x =
      (channelExpansion k (B := B) (D := D) hp hq U).symm (x ≫ r.hom) o.out := rfl

include hp hq in
/-- Equation (3.6) as a single sum over all `G_U`-orbits. Terms with
zero three-point space contribute zero. -/
theorem fusion_multiplicity (hf : f ≠ 0) :
    Module.finrank k (A ⟶ B ⊗ D) =
      ∑ o : FusionOrbits G U Y Z, Module.finrank k
        (FusionIntertwiners k A B D u (v o.out.1) (w o.out.2)) :=
  (fusionHomEquiv k (A := A) (B := B) (D := D) hp hq u v w hf).finrank_eq.trans
    (Module.finrank_pi_fintype k)

end CatLib.CategoricalGroupAction
