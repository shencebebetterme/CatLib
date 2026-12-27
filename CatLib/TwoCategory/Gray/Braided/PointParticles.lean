/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1607 and R1608.
-/
module

public import CatLib.TwoCategory.Gray.Braided.Fusion
public import CatLib.TwoCategory.EmergentFermions.PointParticles.Classification
public import CatLib.FusionCategory.Dimension.DimensionOne

/-! # Point particles of a braided fusion Gray monoid

The point particles are the loops at the tensor unit with their *interchange*
braiding. Its Müger center is the entire loop category. Thus the emergent
fermion test can be applied on the original loops. This does not require a
nondegenerate ambient braiding or the choice of a gapped boundary.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.BraidedFusion

open CategoryTheory Bicategory MonoidalCategory TensorCategory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type*} [Bicategory B] [Strict B]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  {G : MonoidStructure B} (C : BraidedFusion k G)

local notation "Ω" => EndMonoidal G.unit

include C in
omit [IsAlgClosed k] [CharZero k] in
/-- Every point particle is transparent to every other. -/
theorem mugerCenter_loops :
    letI := G.braided
    mugerCenter Ω = ⊤ := by
  let := G.braided
  exact (mugerCenter_eq_top_iff _).mpr C.braid.loop_symmetry_of_braiding

/-- The loop category with its interchange braiding is super-Tannakian
but has no ordinary symmetric fiber functor. -/
def HasEmergentFermions : Prop :=
  letI := C.braid.symmetricLoopsOfBraiding
  IsSuperTannakian k Ω ∧ ¬ IsTannakian k Ω

/-- Detect emergent fermions in any presentation of the point particles. -/
theorem fermions_iff_nontrivial_parity {S : FiniteSupergroup.{w}}
    (h : letI := G.braided; S.Presents k Ω) :
    C.HasEmergentFermions ↔ S.parity ≠ 1 := by
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  exact (and_iff_right (isSuperTannakian_of_symmetric_over k Ω)).trans
    (not_congr h.parity_eq_one_iff.symm)

/-- Classification of the point particles, including uniqueness and the
trivial-parity test. The order of the group can already be read off from
the fusion rules, without using the braiding. -/
theorem pointParticles :
    letI := G.braided
    letI := C.fusion.braidedLoops
    ∃ S : FiniteSupergroup.{w}, S.Presents k Ω ∧
      (∀ T : FiniteSupergroup.{w}, T.Presents k Ω → Nonempty (S.Iso T)) ∧
      (C.HasEmergentFermions ↔ S.parity ≠ 1) ∧
      fusionGlobalFPDim (C := Ω) k = Nat.card S.carrier ∧
      (IsStronglyFusion k G ↔ Subsingleton S.carrier) := by
  let := G.braided
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  obtain ⟨S, hS⟩ := FiniteSupergroup.exists_presents k Ω
  refine ⟨S, hS, fun _ => hS.unique, ?_, hS.order, ?_⟩
  · exact C.fermions_iff_nontrivial_parity hS
  · have one : Subsingleton S.carrier ↔ fusionGlobalFPDim (C := Ω) k = 1 := by
      rw [hS.order, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
      exact ⟨fun h => ⟨h, inferInstance⟩, And.left⟩
    rw [C.fusion.stronglyFusion_iff_subsingleton, one, fusionGlobalFPDim_eq_one_iff_unitClass]
    exact ⟨fun s i => s.elim _ _, fun h => ⟨fun i j => (h i).trans (h j).symm⟩⟩

/-- A numerical test with no choice of presentation. -/
theorem hasEmergentFermions_iff :
    letI := C.fusion.finite
    letI := endRigid G.unit
    letI := C.braid.symmetricLoopsOfBraiding
    letI := C.fusion.braidedLoops
    C.HasEmergentFermions ↔ ∃ X : Ω, ∀ n : ℕ, symmetricDimension k X ≠ n := by
  let := G.braided
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  let := C.fusion.finite
  let := endRigid G.unit
  change (IsSuperTannakian k Ω ∧ ¬ IsTannakian k Ω) ↔ _
  rw [and_iff_right (isSuperTannakian_of_symmetric_over k Ω),
    isTannakian_iff_symmetricDimension_nat_over]
  push Not
  rfl

/-- An odd Frobenius–Perron dimension of the loop category rules out
emergent fermions. -/
theorem no_fermions_of_odd {n : ℕ} (odd : Odd n)
    (dim : letI := C.fusion.braidedLoops; fusionGlobalFPDim (C := Ω) k = n) :
    ¬ C.HasEmergentFermions := by
  let := G.braided
  let := C.fusion.braidedLoops
  let := C.braid.symmetricLoopsOfBraiding
  exact fun h => h.2 (isTannakian_of_odd_fpDim_over k dim odd)

end CatLib.TwoCategory.Gray.BraidedFusion
