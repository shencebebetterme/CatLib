/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:27:21 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braiding
public import CatLib.Models.GradedVec.Twist.SubgroupInclusion
public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraIso
public import CatLib.GroupTheory.AlternatingCochain
public import CatLib.GroupTheory.AbelianTraceSurjective
public import CatLib.GroupTheory.RootableUnits

/-! # Commutative subgroup algebras in a braided graded category

Braided commutativity fixes the commutator of the multiplication cochain.
For an isotropic subgroup such a cochain exists. For nested subgroups
over an algebraically closed field a rescaling on the smaller subgroup
then gives an actual algebra inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory AbelianThreeCocycle
open scoped Classical CatLib.GradedVec.Convolution
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G]
    (v : cocycles G kˣ) {H K : Subgroup G} {ψ : H → H → kˣ}
    (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ)
local notation "hω" => Laws.pentagon v.property
local notation "V" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) (Set.toFinite _))
local notation "Aψ" => algebra H (Set.toFinite _) ψ hψ hω

/-- The braiding on each pair of degrees must be the ratio of the two
structure coefficients in the two orders. -/
theorem isComm_iff :
    letI := twistedBraiding v.property
    IsCommMonObj (Aψ).X ↔ ∀ a b : H, ψ a b / ψ b a = v.val.2 a b := by
  let := twistedBraiding v.property
  let m := multiplication H (Set.toFinite _) ψ
  constructor
  · intro hc a b
    have eq : crossing v.val.2 V V ≫ m = m :=
      congrArg (fun f => f.hom) (IsCommMonObj.mul_comm (Aψ).X)
    let x := basisVector (k := k) H (Set.toFinite _) a
    let y := basisVector (k := k) H (Set.toFinite _) b
    have d := congrArg (fun f : V ⊗ V ⟶ V =>
      f.app ⟨a.val*b.val⟩ (pureTensor V V rfl x y) ⟨(a*b).property⟩) eq
    rw [NatTrans.comp_app, ModuleCat.comp_apply, crossing_pure, map_smul] at d
    change (v.val.2 a b : k) * m.app _ _ _ = m.app _ _ _ at d
    unfold m at d
    rw [multiplication_apply H _ ψ b.property a.property,
      multiplication_apply H _ ψ a.property b.property] at d
    apply div_eq_iff_eq_mul.mpr
    apply Units.ext
    simpa [x, y, basisVector] using d.symm
  · intro he
    constructor
    apply ObjectProperty.hom_ext (IsFinite k G)
    change crossing v.val.2 V V ≫ m = m
    apply homogeneousTensor_ext
    intro a b x y
    by_cases ha : a ∈ H
    · by_cases hb : b ∈ H
      · funext t
        rw [NatTrans.comp_app, ModuleCat.comp_apply, crossing_pure, map_smul]
        change (v.val.2 a b : k) * m.app _ _ _ = m.app _ _ _
        unfold m
        rw [multiplication_apply H _ ψ hb ha, multiplication_apply H _ ψ ha hb,
          div_eq_iff_eq_mul.mp (he ⟨a,ha⟩ ⟨b,hb⟩), Units.val_mul]
        ac_rfl
      · simp [off_zero H (Set.toFinite _) hb y]
    · simp [off_zero H (Set.toFinite _) ha x]

/-- The diagonal criterion constructs the multiplication and proves
commutativity in the actual braided category. -/
theorem exists_comm (diag : ∀ a : H, v.val.2 a a = 1) :
    letI := twistedBraiding v.property
    ∃ (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ),
      IsCommMonObj (algebra H (Set.toFinite _) ψ hψ hω).X := by
  let := twistedBraiding v.property
  obtain ⟨ψ,hψ,comm⟩ := exists_cochain_of_trivial_diagonal (ω := v.val.1)
    (fun a b : H => v.val.2 a b) (pull H.subtype v).property diag
  exact ⟨ψ,hψ,(isComm_iff v hψ).mpr comm⟩

/-- Rescale the smaller multiplication to the restriction of the larger
one and then use the inclusion of homogeneous lines. -/
theorem nonempty_hom_of_le [IsAlgClosed k] {φ : K → K → kˣ}
    (hφ : IsSubgroupAlgebraCochain v.val.1 K φ) (i : H ≤ K) :
    letI := twistedBraiding v.property
    IsCommMonObj (Aψ).X →
      IsCommMonObj (algebra K (Set.toFinite _) φ hφ hω).X →
      Nonempty (Aψ ⟶ algebra K (Set.toFinite _) φ hφ hω) := by
  let := twistedBraiding v.property
  let := rootableByUnitsOfIsAlgClosed k
  intro cp cq
  let r := Subgroup.inclusion i
  let θ (a b : H) := φ (r a) (r b)
  have hθ : IsSubgroupAlgebraCochain v.val.1 H θ :=
    fun a b c => hφ (r a) (r b) (r c)
  obtain ⟨s,hs⟩ := (hψ.rescaling_iff_commutator hθ).mpr fun a b =>
    ((isComm_iff v hψ).mp cp a b).trans (((isComm_iff v hφ).mp cq (r a) (r b)).symm)
  let e := isoOfRescaling H (Set.toFinite _) hω ψ θ hψ hθ s hs
  exact ⟨e.hom ≫ inclusion i hω hθ hφ (fun _ _ => rfl)⟩

end CatLib.GradedVec.SubgroupAlgebra
