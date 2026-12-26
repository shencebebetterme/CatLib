/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:05:12 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicTwist
public import CatLib.FusionCategory.Pointed.Isometry

/-! # Identifying the local category with the negative cyclic model of order four -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 2000000

section
variable {C : Type 1} [Category.{0} C] [PointedFusionCategory ℂ C] [BraidedCategory C]

/-- A chosen isometry of the self-braiding forms on invertible classes
lifts to a complex linear braided tensor equivalence. -/
theorem equivalent_of_form {H : Type} [CommGroup H] [Fintype H] (w : cocycles H ℂˣ)
    (f : H ≃* (Skeleton C)ˣ)
    (hf : letI := PointedBraiding.finiteUnits ℂ C
          ∀ a, (PointedBraiding.fusionForm ℂ C).q (f a) = w.val.2 a a) :
    Nonempty (LinearBraidedEquivalence ℂ C (RibbonModel w)) :=
  PointedBraiding.equivalent_of_form w f hf

end

variable (N : ℕ) [NeZero N]
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts localFusion
  pointedFusion

/-- The class of the N-line generates all local invertibles. -/
def localDegrees : G 1 ≃* (Skeleton D)ˣ := by
  let f : G 1 →* (Skeleton D)ˣ := MonoidHom.mk' (fun a => generator N ^ rep 1 a) (by
    intro a b
    have p : rep 1 (a*b) = (rep 1 a + rep 1 b) % 4 := ZMod.val_add _ _
    rw [p, ← pow_add]
    have h := pow_mod_orderOf (generator N) (rep 1 a + rep 1 b)
    rw [generator_order] at h
    exact h)
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have p (x : G 1) : rep 1 x < orderOf (generator N) := by
      rw [generator_order]
      exact ZMod.val_lt x.toAdd
    have eq := pow_injOn_Iio_orderOf (p a) (p b) h
    exact (degree_rep 1 a).symm.trans ((congrArg (degree 1) eq).trans (degree_rep 1 b))
  · let := (localFusion N).rigid
    let := FusionCategory.simpleUnit (C := D) ℂ
    intro g
    obtain ⟨i,hi⟩ := ((numbering N).trans
      (simpleClassEquivTensorUnits (pointed_local N))).surjective g
    refine ⟨degree 1 i.val, ?_⟩
    change generator N ^ rep 1 (degree 1 i.val) = g
    rw [rep_degree, Nat.mod_eq_of_lt (show i.val < modulus 1 from i.isLt), ← hi]
    exact Units.ext (class_eq N i)

theorem local_isometry :
    letI := PointedBraiding.finiteUnits ℂ D
    ∀ a, (PointedBraiding.fusionForm ℂ D).q (localDegrees N a) = (form 1).q a := by
  let := PointedBraiding.finiteUnits ℂ D
  intro a
  change (PointedBraiding.fusionForm ℂ D).q (generator N ^ rep 1 a) = _
  rw [local_form]
  have h : label 1 (rep 1 a) = a := by rw [label, one_mul, degree_rep]
  apply Units.ext
  exact (twist_label N _).trans ((twist_label 1 (rep 1 a)).symm.trans
    (congrArg (fun x => ((form 1).q x : ℂ)) h))

/-- The local equivalence takes each specified invertible class to the
corresponding degree, in particular the generator to the degree-one line. -/
theorem local_equivalence_on_lines :
    ∃ E : LinearBraidedEquivalence ℂ D (Ambient 1), ∀ a,
      Nonempty (E.equiv.functor.obj (PointedBraiding.rep (localDegrees N a)) ≅
        GradedVec.line ℂ a) :=
  (PointedBraiding.exists_equivalence_on_lines_iff (cocycle 1) (localDegrees N)).mpr
    (local_isometry N)

/-- The target is the group of order four with quadratic form
`i ↦ exp(-πi i²/4)`, including its associator and braiding. -/
theorem local_equivalence : Nonempty (LinearBraidedEquivalence ℂ D (Ambient 1)) :=
  (local_equivalence_on_lines N).nonempty

end CatLib.CyclicMetric
