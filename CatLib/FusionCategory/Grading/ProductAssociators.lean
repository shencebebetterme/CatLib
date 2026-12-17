/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:39:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductComparison
public import CatLib.FusionCategory.Grading.PicardProductPullback
public import CatLib.FusionCategory.Grading.PicardReassociationTorsor

/-! # Transport of the third cohomology torsor

A change of products `J_(gh)(m ⊠ n) ≅ J_g(m) ⊠ J_h(n)` commutes with
rescaling by any three-cochain. It preserves and reflects the pentagon
and the isomorphism relation given by scalar tensorators. Its pullback
on classes therefore intertwines the `H³(G,kˣ)` actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.ProductIso
open CategoryTheory MonoidalCategory TensorReassociation GradedStructure
open CoherentReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P Q : PicardMultiplication k G C} (j : P.ProductIso Q)

/-- Rescaling the associator before or after pulling it back gives the same comparison. -/
theorem pull_scale (a : Q.Reassociation) (z : G → G → G → kˣ) :
    j.pull (Q.scale a z) = P.scale (j.pull a) z := by
  symm
  apply j.pull_unique
  intro g h l m n p
  erw [P.scale_app, Q.scale_app, Functor.map_units_smul, Linear.units_smul_comp,
    Linear.comp_units_smul, Linear.comp_units_smul, j.intertwines_pull a g h l m n p]

/-- The pentagon is equivalent on both sides because the scalar defects coincide. -/
theorem pull_pentagon_iff {a : Q.Reassociation} (ha : Q.CompatibleReassociation a) :
    (∀ Z, (P.comparisons (j.pull a)).reassociation.PentagonAt Z) ↔
      ∀ Z, (Q.comparisons a).reassociation.PentagonAt Z := by
  have h := j.pull_compatible ha
  rw [h.hasDefect.pentagon_iff, ha.hasDefect.pentagon_iff]
  rw [(j.comparison _ _ (j.intertwines_pull a)).defect_eq (fun _ => rfl) h.hasDefect ha.hasDefect]

/-- Pull back an associator, including all four squares and every pentagon. -/
def pullCoherent (a : Q.CoherentReassociation) : P.CoherentReassociation :=
  ⟨j.pull a.val, j.pull_compatible a.property.1, (j.pull_pentagon_iff a.property.1).mpr a.property.2⟩

/-- Pullback on actual associators is a bijection even when neither product
admits coherent associators. Only balanced reassociability of `Q` is used. -/
def coherentEquiv (v : Q.HasReassociation) : Q.CoherentReassociation ≃ P.CoherentReassociation :=
  Equiv.ofBijective j.pullCoherent (by
    constructor
    · intro a b h
      obtain ⟨z,e,_⟩ := a.property.1.existsUnique_scale b.property.1
      have t : j.pull a.val = j.pull b.val := congrArg Subtype.val h
      rw [← e,j.pull_scale] at t
      have w := P.scale_injective (j.pull a.val) ((P.scale_one _).trans t)
      apply Subtype.ext
      rw [← e, ← w, Q.scale_one]
    · intro b
      obtain ⟨a,ha⟩ := v
      obtain ⟨z,e,_⟩ := (j.pull_compatible ha).existsUnique_scale b.property.1
      refine ⟨⟨Q.scale a z,ha.scale z,(j.pull_pentagon_iff (ha.scale z)).mp ?_⟩,
        Subtype.ext ((j.pull_scale a z).trans e)⟩
      rw [j.pull_scale, e]
      exact b.property.2)

/-- The scalar tensorator square is invariant under a change of products. -/
theorem tensorator_iff {a b : Q.Reassociation} (ha : Q.CompatibleReassociation a)
    (hb : Q.CompatibleReassociation b) (q : G → G → kˣ) :
    Q.TensoratorCommutes a b q ↔ P.TensoratorCommutes (j.pull a) (j.pull b) q := by
  obtain ⟨z,e,_⟩ := ha.existsUnique_scale hb
  have x := Q.tensorator_scale_iff a 1 z q
  have y := P.tensorator_scale_iff (j.pull a) 1 z q
  rw [Q.scale_one, e, GradedStructure.intertwines_iff] at x
  rw [P.scale_one, ← j.pull_scale, e, GradedStructure.intertwines_iff] at y
  exact x.trans y.symm

/-- The bijection of classes induced by the actual pullback of associators. -/
def associatorClassesEquiv (v : Q.HasReassociation) :
    CoherentReassociation.Classes Q ≃ CoherentReassociation.Classes P :=
  Quotient.congr (j.coherentEquiv v) (fun a b => exists_congr fun q =>
    j.tensorator_iff a.property.1 b.property.1 q)

@[simp] theorem associatorClassesEquiv_mk (v : Q.HasReassociation) (a : Q.CoherentReassociation) :
    j.associatorClassesEquiv v (CoherentReassociation.classOf a) =
      CoherentReassociation.classOf (j.pullCoherent a) := rfl

/-- The pullback commutes with the action of a three-cocycle on actual comparisons. -/
theorem pullCoherent_twist (a : Q.CoherentReassociation) {z : G → G → G → kˣ}
    (hz : IsAssociatorCocycle z) :
    j.pullCoherent (a.twist hz) = (j.pullCoherent a).twist hz := by
  apply Subtype.ext
  change j.pull (a.twist hz).val = _
  rw [twist_val, j.pull_scale, twist_val]
  rfl

/-- Every equivalence of products induces an equivariant equivalence of the
`H³(G,kˣ)` torsors of associators. -/
theorem associatorClassesEquiv_vadd (a : Q.CoherentReassociation)
    (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
    (x : CoherentReassociation.Classes Q) :
    letI := a.torsor
    letI := (j.pullCoherent a).torsor
    let e := j.associatorClassesEquiv a.property.1.hasReassociation
    e (ξ +ᵥ x) = ξ +ᵥ e x := by
  let := a.torsor
  let := (j.pullCoherent a).torsor
  obtain ⟨z,hz,rfl⟩ := exists_associatorCocycle_of_class ξ
  induction x using Quotient.inductionOn with
  | _ b =>
    change j.associatorClassesEquiv _ (hz.cohomologyClass +ᵥ CoherentReassociation.classOf b) = _
    rw [a.vadd_mk b hz, j.associatorClassesEquiv_mk, j.pullCoherent_twist]
    exact ((j.pullCoherent a).vadd_mk (j.pullCoherent b) hz).symm

end CatLib.PicardMultiplication.ProductIso
