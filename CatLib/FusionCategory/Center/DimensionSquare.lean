/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.DimensionComparison
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Global dimension of the Drinfeld center

For every self-dual ring character, the sum of the squared dimensions of the
central simples is the square of the corresponding sum in the base. The
calculation uses central induction and its restriction multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
  {K : Type*} [Field K] (χ : GrothendieckRing C →+* K)

include k

private theorem character_sum_simples (V : C) :
    χ (GrothendieckRing.of V) = ∑ i : SimpleClass C,
      (Module.finrank k (i.rep ⟶ V) : K) * χ (GrothendieckRing.of i.rep) := by
  conv_lhs => rw [GrothendieckRing.of_eq_sum_simples k V]
  simp [zsmul_eq_mul]

/-- A Grothendieck ring character takes finite biproducts to sums. -/
theorem character_sum_objects {ι : Type*} [Fintype ι] (V : ι → C) :
    χ (GrothendieckRing.of (⨁ V)) = ∑ j, χ (GrothendieckRing.of (V j)) := by
  rw [character_sum_simples k χ (⨁ V)]
  simp_rw [character_sum_simples k χ (V _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let e : (i.rep ⟶ ⨁ V) ≃ₗ[k] ((j : ι) → i.rep ⟶ V j) := {
    toFun := fun f j => f ≫ biproduct.π V j
    invFun := biproduct.lift
    left_inv := fun f => by ext; simp
    right_inv := fun f => by funext; simp
    map_add' := fun f g => by funext; simp
    map_smul' := fun a f => by funext; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum, Finset.sum_mul]

/-- Inducing an object multiplies its character by the scalar attached to the
sum of the simple tensor-dual pairs in the base. -/
theorem character_induction_over (V : C) :
    χ (GrothendieckRing.of (inductionEnd V)) =
      (∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) * χ (GrothendieckRing.of (i.repᘁ : C))) *
        χ (GrothendieckRing.of V) := by
  unfold inductionEnd
  rw [character_sum_objects k χ, Finset.sum_mul]
  simp only [GrothendieckRing.of_tensor, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]

private theorem induction_gram_square (w : C → K)
    (wadd : ∀ V : C, w V = ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ V) : K) * w i.rep)
    (wind : ∀ i : SimpleClass C, w ((inductionAdjunction (C := C) k).1.obj i.rep).1 =
      (∑ j : SimpleClass C, w j.rep ^ 2) * w i.rep) :
    ∑ b : SimpleClass (Center C), w b.rep.1 ^ 2 = (∑ i : SimpleClass C, w i.rep ^ 2) ^ 2 := by
  let F := Center.forget C
  let I := (inductionAdjunction (C := C) k).1
  let a : F ⊣ I := (inductionAdjunction k).2
  let d (i : SimpleClass C) := w i.rep
  let z (b : SimpleClass (Center C)) := w b.rep.1
  let m (i : SimpleClass C) (b : SimpleClass (Center C)) : K := restrictionCoeff k F i b
  let D := ∑ i, d i ^ 2
  have restrict (b : SimpleClass (Center C)) : z b = ∑ i, m i b * d i := wadd _
  have ind (i : SimpleClass C) : ∑ b, m i b * z b = D * d i := by
    have e := wadd (F.obj (I.obj i.rep))
    have me (j : SimpleClass C) : (Module.finrank k (j.rep ⟶ F.obj (I.obj i.rep)) : K) =
        ∑ b, m j b * m i b := by
      simp only [m, ← Nat.cast_mul, ← Nat.cast_sum, adjoint_gram k a]
    simp_rw [me, Finset.sum_mul] at e
    rw [Finset.sum_comm] at e
    calc
      _ = ∑ b, ∑ j, (m j b * m i b) * d j := by
        apply Finset.sum_congr rfl
        intro b _
        rw [restrict, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := e.symm.trans (wind i)
  change ∑ b, z b ^ 2 = D ^ 2
  calc
    _ = ∑ b, ∑ i, d i * (m i b * z b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [pow_two, congrArg (· * z b) (restrict b), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, d i * (D * d i) := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ind]
    _ = D ^ 2 := by
      rw [pow_two]
      change _ = D * ∑ i, d i ^ 2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- The global dimension of the center is the square of the base global dimension
for a ring character invariant under duality. -/
theorem center_globalDimension_square_over
    (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep)) :
    ∑ b : SimpleClass (Center C), χ (GrothendieckRing.of b.rep.1) ^ 2 =
      (∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) ^ 2) ^ 2 := by
  apply induction_gram_square k (fun V => χ (GrothendieckRing.of V)) (character_sum_simples k χ)
  intro i
  change χ (GrothendieckRing.of (inductionEnd i.rep)) = _
  simpa only [hdual, ← sq] using character_induction_over k χ i.rep

/-- The ribbon dimension of the Drinfeld center of a spherical fusion category
is the square of its pivotal global dimension. -/
theorem center_ribbon_globalDimension_square_over (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (hdual : ∀ i : SimpleClass C, pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep) :
    ∑ b : SimpleClass (Center C), ribbonTrace k r b.rep (𝟙 _) ^ 2 =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) ^ 2 := by
  simp_rw [centerDimension_eq_pivotalDimension_over k p r ht]
  apply induction_gram_square k (pivotalDimension k p) (pivotalDimension_sum_simples k p)
  intro i
  change pivotalDimension k p (inductionEnd i.rep) = _
  unfold inductionEnd
  rw [pivotalDimension_biproduct, Finset.sum_mul]
  simp_rw [pivotalDimension_tensor, hdual]
  exact Finset.sum_congr rfl fun j _ => by ring

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  {K : Type*} [Field K] (χ : GrothendieckRing C →+* K)

/-- Central induction over the complex numbers scales the character by the regular dimension. -/
theorem character_induction (V : C) :
    χ (GrothendieckRing.of (inductionEnd V)) =
      (∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) * χ (GrothendieckRing.of (i.repᘁ : C))) *
        χ (GrothendieckRing.of V) :=
  character_induction_over ℂ χ V

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The square formula for a self-dual character of a complex fusion category. -/
theorem center_globalDimension_square
    (hdual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = χ (GrothendieckRing.of i.rep)) :
    ∑ b : SimpleClass (Center C), χ (GrothendieckRing.of b.rep.1) ^ 2 =
      (∑ i : SimpleClass C, χ (GrothendieckRing.of i.rep) ^ 2) ^ 2 :=
  center_globalDimension_square_over ℂ χ hdual

/-- The ribbon dimension of the Drinfeld center of a spherical fusion category
is the square of its pivotal global dimension. -/
theorem center_ribbon_globalDimension_square (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (hdual : ∀ i : SimpleClass C, pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep) :
    ∑ b : SimpleClass (Center C), ribbonTrace ℂ r b.rep (𝟙 _) ^ 2 =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) ^ 2 :=
  center_ribbon_globalDimension_square_over ℂ p r ht hdual

end CatLib.FusionCenter
