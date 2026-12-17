/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:30:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CanonicalFourthDual
public import CatLib.TensorCategory.Sphericalization.SphericalCoverMonoidal

/-! # Sphericity of the canonical pivotalization (EGNO 7.21.10)

A normalized lift has a normalized inverse transpose. Consequently the
tautological comparison is a pivot on the rigid category of lifts. Its
trace is the ambient trace, so the fourth-dual trace identity gives
sphericity on all objects, without decomposing the cover into simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "F" => doubleDual C
local notation "δ" => canonicalFourthDual (C := C) k

private theorem inverse_square {X : C} (t : X ≅ (F).obj X)
    (e : t.hom ≫ (F).map t.hom = (δ).hom.app X) :
    (F).map t.inv ≫ t.inv = (δ).inv.app X := by
  apply (cancel_epi ((δ).hom.app X)).mp
  rw [Iso.hom_inv_id_app, ← e, Category.assoc, ← Category.assoc ((F).map t.hom),
    ← Functor.map_comp, t.hom_inv_id, (F).map_id, Category.id_comp, t.hom_inv_id]
  rfl

/-- Inverse transposition of a normalized lift squares to the dual comparison. -/
theorem canonicalFourthDual_dual_square {X : C} (t : X ≅ (F).obj X)
    (e : t.hom ≫ (F).map t.hom = (δ).hom.app X) :
    (dualIso t).symm.hom ≫ (F).map (dualIso t).symm.hom =
      rightAdjointMate ((δ).inv.app X) := by
  rw [← inverse_square k t e, comp_rightAdjointMate]
  rfl

/-- The fourth-dual isomorphism on a dual object is the inverse transpose. -/
theorem canonicalFourthDual_dual (X : C) :
    (δ).hom.app (Xᘁ : C) = rightAdjointMate ((δ).inv.app X) := by
  obtain ⟨p, hp⟩ := exists_balanced_comparison (C := C) k
  have simple (i : SimpleClass C) :
      (δ).hom.app (i.repᘁ : C) = rightAdjointMate ((δ).inv.app i.rep) := by
    let := simple_rightDual k i.rep
    let s : i.rep ≅ (F).obj i.rep := p.app i.rep
    have hs : Balanced s := hp i
    rw [canonicalFourthDual_app k _ hs.dual]
    exact canonicalFourthDual_dual_square k s (canonicalFourthDual_app k _ hs).symm
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition k X
  let V (i : Fin n) := (J i).rep
  let a (i : Fin n) := biproduct.ι V i ≫ e.inv
  let b (i : Fin n) := e.hom ≫ biproduct.π V i
  have total : ∑ i, b i ≫ a i = 𝟙 X := by
    simp only [a, b, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  have sum := congrArg rightAdjointMate total
  rw [rightMate_sum, rightAdjointMate_id] at sum
  simp only [comp_rightAdjointMate] at sum
  have move (i : Fin n) : (b i)ᘁ ≫ (δ).hom.app (Xᘁ : C) =
      (b i)ᘁ ≫ rightAdjointMate ((δ).inv.app X) := by
    have nat : (b i)ᘁ ≫ (δ).hom.app (Xᘁ : C) =
        (δ).hom.app ((V i)ᘁ : C) ≫ (F).map ((F).map (rightAdjointMate (b i))) :=
      (δ).hom.naturality (rightAdjointMate (b i))
    have h := congrArg rightAdjointMate ((δ).inv.naturality (b i))
    rw [nat, simple (J i)]
    simpa only [comp_rightAdjointMate, Functor.id_map, Functor.comp_map, doubleDual] using h
  calc
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ (δ).hom.app (Xᘁ : C) := by rw [sum, Category.id_comp]
    _ = (∑ i, (a i)ᘁ ≫ (b i)ᘁ) ≫ rightAdjointMate ((δ).inv.app X) := by
      simp only [Preadditive.sum_comp, Category.assoc, move]
    _ = _ := by rw [sum, Category.id_comp]

namespace CanonicalCover

/-- The category of objects equipped with a lift whose square is canonical. -/
abbrev Cover (C : Type*) [Category* C] [FusionCategory k C] :=
  SphericalCover (canonicalFourthDual (C := C) k)

local notation "D" => Cover k C

/-- Tensor products use the canonical double-dual tensor comparison. -/
@[instance_reducible] def monoidal : MonoidalCategory D :=
  SphericalCover.coverMonoidal (canonicalFourthDual_tensor k)
    ⟨doubleDualUnit, (canonicalFourthDual_unit k).symm⟩ rfl

attribute [local instance] monoidal

/-- Dualization takes a normalized lift to its inverse transpose. -/
def dual (A : D) : D :=
  ⟨A.objᘁ, (dualIso A.lift.1).symm, (canonicalFourthDual_dual_square k A.lift.1 A.lift.2).trans
    (canonicalFourthDual_dual k A.obj).symm⟩

@[instance_reducible] def pairing (A : D) : ExactPairing A (dual k A) where
  coevaluation' := ⟨η_ A.obj (A.objᘁ), lift_dual_cup A.lift.1⟩
  evaluation' := ⟨ε_ A.obj (A.objᘁ), lift_dual_cap A.lift.1⟩
  evaluation_coevaluation' := Subtype.ext (ExactPairing.evaluation_coevaluation A.obj (A.objᘁ))
  coevaluation_evaluation' := Subtype.ext (ExactPairing.coevaluation_evaluation A.obj (A.objᘁ))

@[instance_reducible] def rightRigid : RightRigidCategory D where
  rightDual A := { rightDual := dual k A, exact := pairing k A }

attribute [local instance] rightRigid

/-- The component of the pivot on a lift is precisely the given comparison. -/
def bidualIso (A : D) : A ≅ (doubleDual D).obj A :=
  SphericalCover.isoMk A.lift.1 rfl

@[instance_reducible] def rigid : RigidCategory D where
  rightDual := (rightRigid (C := C) k).rightDual
  leftDual A := {
    leftDual := dual k A
    exact := @exactPairingCongrRight D _ _ (dual k A) A (dual k (dual k A))
      (pairing k (dual k A)) (bidualIso k A) }

attribute [local instance] rigid

/-- The tautological pivot, with naturality and tensor compatibility. -/
def pivotal : PivotalStructure D where
  iso := NatIso.ofComponents (bidualIso k) fun f => Subtype.ext f.2
  tensor _ _ := Subtype.ext rfl

/-- EGNO 7.21.10. All normalized lifts have equal dimensions on duals. -/
theorem pivotal_isSpherical : (pivotal (C := C) k).IsSpherical := by
  intro A
  exact End.ext (Subtype.ext (congrArg End.asHom (canonicalFourthDual_lift_balanced k A)))

end CanonicalCover
end CatLib.FusionCenter
