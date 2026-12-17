/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Duality

/-! # Duality between distinct homogeneous lines in a recoupling category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CatLib
open CatLib.FusionChannels
namespace CatLib.RecouplingDuality
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

def cup (a b : I) (s : k) : N.tensorUnit k ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  hom fun d => if h : d = N.unit then by
    subst d
    exact N.unitCoeff.smulRight (s • N.pure _ _ a b N.unit (lineOne a) (lineOne b))
  else 0

@[simp] theorem cup_apply (a b : I) (s : k) :
    component (cup N a b s) N.unit N.unitGenerator =
      s • N.pure _ _ a b N.unit (lineOne a) (lineOne b) := by simp [cup]

def cap (a b : I) : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ N.tensorUnit k :=
  hom fun d => N.desc _ _ d fun i j =>
    if hi : a = i then if hj : b = j then
      (LinearMap.proj ⟨hi⟩).smulRight ((LinearMap.proj ⟨hj⟩).smulRight (fun _ => (1 : k)))
    else 0 else 0

@[simp] theorem cap_apply (a b : I) (h : N.allows a b N.unit) :
    component (cap (k := k) N a b) N.unit
      (N.pure _ _ a b N.unit (lineOne a) (lineOne b)) = N.unitGenerator := by
  simp [cap,h]
  funext i
  change (1:k) * (1*1) = 1
  simp

theorem cap_off (a b d : I) (hd : d ≠ N.unit)
    (w : Fiber (N.tensor (GradedVec.line k a) (GradedVec.line k b)) d) :
    component (cap N a b) d w = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off k hd.symm) _ _

open MonoidalCategory
variable {N} (A : N.Recoupling k)

/-- A unit vacuum entry on both alternating triples identifies the two lines as duals. -/
@[instance_reducible] def linePairing (a b : I) (hba : N.allows b a N.unit)
    (h₁ : A.F a b a a N.unit N.unit = 1) (h₂ : A.F b a b b N.unit N.unit = 1) :
    ExactPairing (C := A.Space) (GradedVec.line k a) (GradedVec.line k b) where
  coevaluation' := cup N a b 1
  evaluation' := cap N b a
  coevaluation_evaluation' := by
    let L : A.Space := GradedVec.line k b
    change _ = (ρ_ L).hom ≫ (λ_ L).inv
    apply (cancel_epi (ρ_ L).inv).1
    apply (cancel_mono (λ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    change (N.rightUnitor _).inv ≫ N.tensorHom (𝟙 _) (cup N a b 1) ≫
      assocInv A _ _ _ ≫ N.tensorHom (cap N b a) (𝟙 _) ≫ (N.leftUnitor _).hom = 𝟙 _
    apply from_line_ext
    simp only [component_comp, rightUnitor_inv_apply, tensorHom_pure, cup_apply, component_id,
      map_smul, assocInv_pure, map_sum]
    rw [Finset.sum_eq_single N.unit]
    · simp [FusionChannels.leftUnitor, hba, h₂]
    · intro d _ hd
      simp [cap_off N b a d hd]
    · simp
  evaluation_coevaluation' := by
    let L : A.Space := GradedVec.line k a
    change _ = (λ_ L).hom ≫ (ρ_ L).inv
    apply (cancel_epi (λ_ L).inv).1
    apply (cancel_mono (ρ_ L).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    change (N.leftUnitor _).inv ≫ N.tensorHom (cup N a b 1) (𝟙 _) ≫
      assocHom A _ _ _ ≫ N.tensorHom (𝟙 _) (cap N b a) ≫ (N.rightUnitor _).hom = 𝟙 _
    apply from_line_ext
    simp only [component_comp, leftUnitor_inv_apply, tensorHom_pure, cup_apply, component_id,
      map_smul, LinearMap.smul_apply, assocHom_pure, map_sum]
    rw [Finset.sum_eq_single N.unit]
    · simp [FusionChannels.rightUnitor, hba, h₁]
    · intro d _ hd
      simp [cap_off N b a d hd]
    · simp

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Extend specified left and right duals of the simple lines by finite biproducts. -/
@[instance_reducible] def rigidOfLines (d : I → I)
    (pair : ∀ i, ExactPairing (C := A.Space) (GradedVec.line k i) (GradedVec.line k (d i)))
    (op : ∀ i, ExactPairing (C := A.Space) (GradedVec.line k (d i)) (GradedVec.line k i)) :
    RigidCategory A.Space where
  rightDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasRightDual (C := A.Space) (L i) :=
      { rightDual := GradedVec.line k (d (e i).1), exact := pair _ }
    exact hasRightDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)
  leftDual X := by
    letI := Fintype.ofFinite (GradedVec.BasisIndex k X)
    let e := (Fintype.equivFin (GradedVec.BasisIndex k X)).symm
    let L (i : Fin _) : A.Space := GradedVec.line k (e i).1
    letI (i : Fin _) : HasLeftDual (C := A.Space) (L i) :=
      { leftDual := GradedVec.line k (d (e i).1), exact := op _ }
    exact hasLeftDualOfBiproduct L (GradedVec.homogeneousBasisIso k X e)

end CatLib.RecouplingDuality
