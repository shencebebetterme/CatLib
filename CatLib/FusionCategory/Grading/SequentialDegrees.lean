/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:53:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LocalDegrees
public import CatLib.FusionCategory.SequentialCondensation
public import CatLib.GroupTheory.QuotientTower

/-! # Successive local condensation and quotient gradings

Suppose the degrees of the base algebra form a normal subgroup.
The degree support of a local algebra lifts to the support of its
ambient algebra, so the support orders and the neutral dimensions
multiply. If the ambient support is also normal, the local support
is normal even when the intermediate grading has empty components.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules.Sequential
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 6400

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (A : C) [MonObj A] [IsCommMonObj A] [fa : Fact (IsConnectedEtaleAlgebraObject k A)]
attribute [local instance] baseFusion baseRigid
variable (B : CommMon (LocalModules A)) [fb : Fact (connectedEtale k (LocalModules A) B)]
    {G : Type*} [Group G] (γ : FusionGrading k C G) [(fa.out.degreeSupport γ).Normal]
attribute [local instance] relComm ambComm

local notation "V" => Functor.obj (ambientAlgebra A) B
local notation "H" => IsConnectedEtaleAlgebraObject.degreeSupport fa.out γ
local notation "K" => IsConnectedEtaleAlgebraObject.degreeSupport (ambientEtale k A B) γ
local notation "π" => QuotientGroup.mk' (H)
local notation "hb" => id (α := IsConnectedEtaleAlgebraObject k B.X) fb.out
local notation "δ" => IsConnectedEtaleAlgebraObject.localGrading fa.out γ

/-- Support of the second algebra in the quotient grading. -/
def relativeDegreeSupport : Subgroup (G ⧸ H) :=
  letI := SimpleClass.fintype k (LocalModules A)
  (hb).degreeSupport (δ)

local notation "J" => relativeDegreeSupport k A B γ

theorem ambient_degreeSupport :
    (K) = (J).comap (π) := by
  let := SimpleClass.fintype k (LocalModules A)
  ext g
  rw [IsConnectedEtaleAlgebraObject.mem_degreeSupport,Subgroup.mem_comap]
  change (∃ i : SimpleClass C, (∃ f : i.rep ⟶ B.X.obj.A, f ≠ 0) ∧ γ.degree i = g) ↔
    (π) g ∈ (hb).degreeSupport (δ)
  rw [(hb).mem_degreeSupport,← γ.homogeneousPart_fpDim_pos_iff,
    ← (δ).homogeneousPart_fpDim_pos_iff]
  exact fa.out.local_graded_carrier_pos_iff γ g B.X

theorem relative_degreeSupport :
    (K).map (π) = (J) :=
  QuotientGroup.tower_image _ _ _ (ambient_degreeSupport k A B γ)

theorem card_ambient_degreeSupport :
    Nat.card (K) = Nat.card (H) * Nat.card (J) := by
  rw [ambient_degreeSupport,Subgroup.card_comap_of_surjective _ (QuotientGroup.mk'_surjective _),
    QuotientGroup.ker_mk']

omit fb in
theorem ambient_neutral_fpDim :
    letI := SimpleClass.fintype k (LocalModules A)
    fusionFPDim k (γ.homogeneousPart 1 (V).X).obj =
      fusionFPDim k (γ.homogeneousPart 1 A).obj * fusionFPDim k ((δ).homogeneousPart 1 B.X).obj := by
  let := SimpleClass.fintype k (LocalModules A)
  have h := fa.out.fpDim_local_graded_carrier γ 1 B.X
  rw [map_one] at h
  exact h

variable [((ambientEtale k A B).degreeSupport γ).Normal]

theorem relative_degreeSupport_normal : (J).Normal :=
  QuotientGroup.tower_normal _ _ _ (ambient_degreeSupport k A B γ)

/-- Comparing the quotient groups of staged and direct condensation. -/
def degreeEquiv :
    letI := relative_degreeSupport_normal k A B γ
    (G ⧸ H) ⧸ J ≃* G ⧸ K :=
  letI := relative_degreeSupport_normal k A B γ
  QuotientGroup.quotientTowerEquiv _ _ _ (ambient_degreeSupport k A B γ)

theorem degreeEquiv_mk (g : G) :
    letI := relative_degreeSupport_normal k A B γ
    degreeEquiv k A B γ (QuotientGroup.mk' (J) ((π) g)) = QuotientGroup.mk' (K) g := by
  let := relative_degreeSupport_normal k A B γ
  exact QuotientGroup.quotientTowerEquiv_mk _ _ _ (ambient_degreeSupport k A B γ) g

attribute [local instance] relFusion relRigid ambFusion ambRigid

local notation "F" => flattenLocal A B
local notation "r" => IsConnectedEtaleAlgebraObject.localGrading (hb) (δ)
local notation "d" => IsConnectedEtaleAlgebraObject.localGrading (ambientEtale k A B) γ

/-- Flattening preserves each homogeneous mass separately. -/
theorem fpDim_flattenLocal_homogeneous (M : LocalModules B.X) (g : G) :
    letI := SimpleClass.fintype k (LocalModules A)
    letI := SimpleClass.fintype k (LocalModules B.X)
    letI := SimpleClass.fintype k (LocalModules (V).X)
    letI : ((hb).degreeSupport (δ)).Normal := relative_degreeSupport_normal k A B γ
    fusionFPDim k ((d).homogeneousPart (QuotientGroup.mk' (K) g) ((F).obj M)).obj =
      fusionFPDim k ((r).homogeneousPart
        (QuotientGroup.mk' ((hb).degreeSupport (δ)) ((π) g)) M).obj := by
  let := SimpleClass.fintype k (LocalModules A)
  let := SimpleClass.fintype k (LocalModules B.X)
  let := SimpleClass.fintype k (LocalModules (V).X)
  let : ((hb).degreeSupport (δ)).Normal := relative_degreeSupport_normal k A B γ
  have q := (ambientEtale k A B).fpDim_local_graded_carrier γ g ((F).obj M)
  change fusionFPDim k (γ.homogeneousPart g M.obj.A.obj.A).obj = _ at q
  apply mul_left_cancel₀ (zero_lt_one.trans_le
    ((ambientEtale k A B).one_le_neutral_fpDim γ)).ne'
  rw [← q,fa.out.fpDim_local_graded_carrier γ g M.obj.A,
    (hb).fpDim_local_graded_carrier (δ) ((π) g) M,ambient_neutral_fpDim k A B γ,mul_assoc]

/-- Flattening preserves and reflects every homogeneous component.
This compares all local modules, including nonsimple objects. -/
theorem component_flattenLocal_iff (M : LocalModules B.X) :
    letI := SimpleClass.fintype k (LocalModules A)
    letI := SimpleClass.fintype k (LocalModules B.X)
    letI := SimpleClass.fintype k (LocalModules (V).X)
    letI := relative_degreeSupport_normal k A B γ
    letI : ((hb).degreeSupport (δ)).Normal := relative_degreeSupport_normal k A B γ
    ∀ x : (G ⧸ H) ⧸ J,
      (d).component k _ (degreeEquiv k A B γ x) ((F).obj M) ↔ (r).component k _ x M := by
  let := SimpleClass.fintype k (LocalModules A)
  let := SimpleClass.fintype k (LocalModules B.X)
  let := SimpleClass.fintype k (LocalModules (V).X)
  let := relative_degreeSupport_normal k A B γ
  let : ((hb).degreeSupport (δ)).Normal := relative_degreeSupport_normal k A B γ
  intro x
  rw [(d).component_iff_homogeneousPart_fpDim,(r).component_iff_homogeneousPart_fpDim]
  constructor
  · intro t y p
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (J) y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (H) z
    apply (degreeEquiv k A B γ).injective
    rw [degreeEquiv_mk]
    exact t _ ((fpDim_flattenLocal_homogeneous k A B γ M g).symm ▸ p)
  · intro t y p
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (K) y
    rw [← degreeEquiv_mk k A B γ g]
    apply congrArg
    exact t _ ((fpDim_flattenLocal_homogeneous k A B γ M g) ▸ p)

end CatLib.LocalModules.Sequential
