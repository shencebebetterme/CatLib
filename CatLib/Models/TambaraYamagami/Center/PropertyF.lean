/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:41:13 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Lagrangian
public import CatLib.FusionCategory.Braid.LargeMinor
public import CatLib.FusionCategory.Pointed.BraidImage
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.FusionCategory.Center.MugerNondegenerate

/-! # A pointed Morita partner for the full Tambara–Yamagami center -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open CategoryTheory FusionCenter ArtinBraid
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ] (H : AddSubgroup A)
local notation "Z" => Center (Category χ τ)
local instance : BraidedFusionCategory ℂ Z := BraidedFusionCategory.ofExisting ℂ _

abbrev Selected := (H × Bool) ⊕ {p : H × H // p.1 < p.2}

def select : Selected H ↪ Labels χ where
  toFun
    | .inl (a,b) => .inl (a.val,b)
    | .inr p => .inr (.inl ⟨(p.val.1.val,p.val.2.val),p.property⟩)
  inj' := by
    rintro (⟨a,b⟩|⟨⟨a,b⟩,ab⟩) (⟨x,y⟩|⟨⟨x,y⟩,xy⟩) <;> simp

def row : Selected H ↪ SimpleClass Z :=
  (select χ H).trans (labels χ τ).toEmbedding

theorem selected_even (i : Selected H) :
    ∃ P : EvenData χ, P.S ⊆ H ∧ obj χ τ (select χ H i) = P.object τ := by
  rcases i with ⟨a,b⟩|⟨⟨a,b⟩,ab⟩
  · refine ⟨single χ a.val b,?_,rfl⟩
    exact Set.singleton_subset_iff.mpr a.property
  · refine ⟨pair χ τ a.val b.val (show a.val < b.val from ab).ne,?_,rfl⟩
    exact Set.insert_subset a.property (Set.singleton_subset_iff.mpr b.property)

theorem symmetric_rows (h : Lagrangian χ H) (i j : Selected H) :
    Centralizes (row χ τ H i).rep (row χ τ H j).rep := by
  have iso (u : Selected H) : ∃ P : EvenData χ, P.S ⊆ H ∧ Nonempty ((row χ τ H u).rep ≅ P.object τ) := by
    obtain ⟨P,p,e⟩ := selected_even χ τ H u
    exact ⟨P,p,⟨SimpleClass.repOfIso (obj χ τ (select χ H u)) ≪≫ eqToIso e⟩⟩
  obtain ⟨P,p,⟨a⟩⟩ := iso i
  obtain ⟨Q,q,⟨b⟩⟩ := iso j
  exact (((P.centralizes τ Q h p q).of_mono_right b.hom).symm.of_mono_right a.hom).symm

theorem rep_dimension (l : Labels χ) : fusionFPDim ℂ (label χ τ l).rep = weight χ l :=
  (fusionFPDim_iso ℂ (SimpleClass.repOfIso (obj χ τ l))).trans (fpDim χ τ l)

theorem selected_mass [Fintype H] :
    (∑ i, fusionFPDim ℂ (row χ τ H i).rep ^ 2) = 2 * (Fintype.card H : ℝ)^2 := by
  have e (i) : fusionFPDim ℂ (row χ τ H i).rep = weight χ (select χ H i) :=
    rep_dimension χ τ _
  simp_rw [e]
  have t := Lens.triangular (fun _ _ : H => 1) (by intros; rfl)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  simp only [Fintype.sum_sum_type,select,Function.Embedding.coeFn_mk,
    weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num
  rw [sq]
  exact_mod_cast t

theorem integral [Fintype H] (h : Lagrangian χ H) : IsIntegralFusion (C := Z) ℂ := by
  let := SimpleClass.fintype ℂ (Z)
  intro X
  apply (integralClasses_iff ℂ X).mp
  intro i _
  obtain ⟨l,rfl⟩ := label_surjective χ τ i
  change ∃ n : ℤ, fusionFPDim ℂ (label χ τ l).rep = n
  rw [rep_dimension]
  rcases l with ⟨a,b⟩|p|⟨q,b⟩
  · exact ⟨1,by simp [weight]⟩
  · exact ⟨2,by simp [weight]⟩
  · exact ⟨Fintype.card H,by simp [weight,h.card,Real.sqrt_sq]⟩

/-- Naidu–Rowell, Proposition 5.6. The symmetric subcategory generated
by the diagonal and two-element orbits inside H has dimension at least
2|H|². This is the full square root of the center dimension. -/
theorem lagrangian_propertyF (h : Lagrangian χ H) :
    IsGroupTheoreticalFusion ℂ Z ∧ PropertyF Z := by
  let := SimpleClass.fintype ℂ (Z)
  let := SimpleClass.fintype ℂ (Category χ τ)
  let := Fintype.ofFinite H
  obtain ⟨S,comm,size⟩ := Metaplectic.symmetric_family (row χ τ H) (symmetric_rows χ τ H h)
  have gt := ClosedSimpleClasses.groupTheoretical_of_large_symmetric
    (isMugerNondegenerate_center ℂ) (integral χ τ H h) comm (by
      rw [globalFPDim_center,globalFPDim,h.card]
      rw [selected_mass] at size
      push_cast
      nlinarith [S.fpDim_pos])
  exact ⟨gt,gt.propertyF⟩

end CatLib.TambaraYamagami.Double

namespace CatLib.TambaraYamagami
open CategoryTheory FusionCenter ArtinBraid
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false

/-- Proposition 5.6 independently of the ordering used to enumerate pairs. -/
theorem center_propertyF {A : Type} [AddCommGroup A] [de : DecidableEq A] [Fintype A]
    {χ : A → A → ℂˣ} (τ : ℂ) [IsParameterPair χ τ] {H : AddSubgroup A}
    (h : Lagrangian χ H) :
    IsGroupTheoreticalFusion ℂ (Center (Category χ τ)) ∧ PropertyF (Center (Category χ τ)) := by
  classical
  let lo : LinearOrder A := linearOrderOfSTO WellOrderingRel
  have eq : de = lo.toDecidableEq := Subsingleton.elim _ _
  subst de
  exact Double.lagrangian_propertyF χ τ H h

end CatLib.TambaraYamagami
