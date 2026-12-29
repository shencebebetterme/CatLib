/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:03:05 +08:00
-/
module

public import CatLib.Classification.RankFive.MixedCondensation
public import CatLib.Classification.RankFive.RankFourModels
public import CatLib.TensorCategory.Deequivariantization.Prime

/-!
# Nonintegral dimensions in the mixed rank-five case

Condensing the pointed subcategory gives a Fibonacci square. This
determines the dimensions of both noninvertible orbits and gives a
pseudo-unitary conjugate of the original braided category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.MixedInvolution
open CategoryTheory MonoidalCategory ClosedSimpleClasses Deequivariantization
open scoped Classical goldenRatio
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1100000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (m : MixedInvolution C)
local notation "P" => invertibles ℂ C

/-- Condense the transparent involution using any prescribed group of
order two. The quotient and the object dimensions come from the same
function algebra. -/
theorem fibonacci_quotient (ni : ¬ IsIntegralFusion (C := C) ℂ)
    (G : Type) [Group G] [Fintype G] (g2 : Nat.card G = 2) :
    ∃ (F : FDRep ℂ G ⥤ C) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ)
      (_ : F.Full) (_ : F.Faithful) (tr : ∀ V X, Centralizes X (F.obj V)),
      fusionFPDim ℂ (m.label 2).rep = 2 * φ ∧ fusionFPDim ℂ (m.label 3).rep = φ ^ 2 ∧
      letI := braidedFusion F tr
      RankFour.Model.fibonacciSquared.Represents (Modules F) := by
  have sym := m.central.trans (centralizer_antitone (show (P) ≤ ⊤ from le_top))
  have tan : (P).Tannakian := by
    apply ((P).tannakian_iff sym).mpr
    let := (P).symmetryOfTransparent m.central
    exact ((P).positive_of_stabilizer m.central (m.label 2) m.stabilizer).isTannakian
  have central := m.central
  rw [centralizer,property_top] at central
  obtain ⟨F,b,a,l,full,faith,tr,im⟩ :=
    prime_embedding G (by rw [g2]; decide) (P) central tan (by rw [g2]; exact m.pointed_dimension)
  let A := (algebra F).X
  have et := functionAlgebra_connectedEtale F
  have pt : (P).property A := by rw [← im]; exact F.obj_mem_essImage _
  have dim : fusionFPDim ℂ A = 2 := (fpDim_regular_embedding F).trans (by rw [g2]; norm_num)
  obtain ⟨iso⟩ := m.algebra_iso et pt dim
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  obtain ⟨e,unit,du,dv,dw⟩ := m.quotient_labels et iso dim
  have four : Nat.card (SimpleClass (Modules F)) = 4 := (Nat.card_congr e.symm).trans (Nat.card_fin _)
  have rank := (Fintype.card_congr m.label.symm).trans (Fintype.card_fin _)
  have niD : ¬ IsIntegralFusion (C := Modules F) ℂ := by
    intro h
    apply ni
    intro X
    rw [← fusionFPDim_map ℂ (rightModuleMonad A).free (RightModules.freeTensoratorIso A)
      (RightModules.freeTensorUnitIso A) X]
    exact h _
  have rep := fibonacci_of_nonintegral_quotient rank F tr g2 four niD
  obtain ⟨p,q⟩ := RankFour.Model.fibonacci_dimensions_of_eq rep e unit (du.trans dv.symm)
  exact ⟨F,b,a,l,full,faith,tr,by linarith,dw.symm.trans q,rep⟩

/-- The fixed orbit has dimension twice the golden ratio, and the two
members of the free noninvertible orbit have dimension its square. -/
theorem of_nonintegral (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C) ∧
      fusionFPDim ℂ (m.label 2).rep = 2 * φ ∧ fusionFPDim ℂ (m.label 3).rep = φ ^ 2 := by
  have g2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by simp [Nat.card_eq_fintype_card]
  obtain ⟨F,b,a,l,full,faith,tr,d,e,rep⟩ := m.fibonacci_quotient ni _ g2
  let := braidedFusion F tr
  obtain ⟨r⟩ := rep
  have four := (Nat.card_congr r.indices.symm).trans (Nat.card_fin 4)
  have rank := (Fintype.card_congr m.label.symm).trans (Fintype.card_fin _)
  exact ⟨galois_pseudoUnitary_of_transparent_two_rank_four rank F tr g2 four,d,e⟩

end CatLib.RankFive.MixedInvolution
