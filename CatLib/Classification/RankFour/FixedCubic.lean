/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:36:17 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.FixedDimensions

/-! # The first-indicator contradiction in the fixed-invertible cubic case -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid fusionCategory_center
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem two_double_constituents {ι : Type*} [Fintype ι] (m : ι → ℕ) (B : Bool ↪ ι)
    (low : ∀ t, 2 ≤ m (B t)) (upper : (∑ i, m i^2) ≤ 8) :
    (∀ t, m (B t) = 2) ∧ (∀ i, i ≠ B false → i ≠ B true → m i=0) := by
  classical
  have diff : B false ≠ B true := B.injective.ne (by decide)
  let S : Finset ι := {B false,B true}
  have part := Finset.sum_le_sum_of_subset (f := fun i => m i^2) (Finset.subset_univ S)
  have sum : (∑ i ∈ S, m i^2) = m (B false)^2 + m (B true)^2 := Finset.sum_pair diff
  rw [sum] at part
  have l := low false
  have r := low true
  have a : m (B false) = 2 := by nlinarith [Nat.mul_self_le_mul_self l, Nat.mul_self_le_mul_self r]
  have b : m (B true) = 2 := by nlinarith [Nat.mul_self_le_mul_self l, Nat.mul_self_le_mul_self r]
  refine ⟨fun t => by cases t <;> assumption, fun i ia ib => ?_⟩
  have outside : i ∉ S := by simpa [S] using ⟨ia,ib⟩
  have h := Finset.sum_le_sum_of_subset (f := fun i => m i^2) (Finset.subset_univ (insert i S))
  rw [Finset.sum_insert outside,sum,a,b] at h
  nlinarith

/-- If the signed dimensions of the two remaining simple objects, together with
one, are rationally linearly independent, a nonunit invertible forces sphericality.
This is the central-induction obstruction of Proposition 5.2. -/
theorem spherical_of_invertible_of_independent_dimensions (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (inv : IsTensorInvertible (e 1).rep)
    (ind : LinearIndependent ℚ ![(1:ℂ),positiveLiftDimension sd (e 2),positiveLiftDimension sd (e 3)]) :
    AdmitsSphericalStructure C := by
  by_contra ns
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let L := simpleClasses sd
  let F := Center.forget (Cover sd)
  let P := coverPivotal sd
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  let R := ribbonCenterOfSpherical ℂ P (coverPivotal_spherical sd)
  let D := signedSquaredDimension sd
  let d (i : Fin 4) := positiveLiftDimension sd (e i)
  have hr : Fintype.card (SimpleClass C) = 4 := by simpa using (Fintype.card_congr e).symm
  have gu : e 1 ≠ fusionUnitClass ℂ := hu ▸ e.injective.ne (by decide : (1:Fin 4) ≠ 0)
  have row := fixed_action_of_nonspherical sd e hu inv ns
  obtain ⟨r,p,q,rs,unit,gen,expansion⟩ := fixed_dimension_expansion sd e hu row
  obtain ⟨B,prop⟩ := fixed_central_pair_of_nonspherical sd e hu inv ns
  let m (b : Bool) (i : Fin 4) (z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ F (L (b,e i)) z
  let w (t : Bool) (i : Fin 4) : ℤ := (m false i (B t):ℤ) - m true i (B t)
  have u (t : Bool) : m false 0 (B t) = 1 := by
    have iso := signedObjectIso sd false (e 0) ≪≫ eqToIso (congrArg (positive sd) hu) ≪≫ positiveUnitIso sd
    exact (Linear.homCongr ℂ iso (Iso.refl _)).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ (𝟙_ (Cover sd)) (B t).rep.1).trans (prop t).1)
  have w0 (t) : w t 0 = 1 := by
    have hz := unit_sign_restriction_disjoint sd (B t)
    rw [← hu] at hz
    change m true 0 (B t) * m false 0 (B t) = 0 at hz
    rw [u,mul_one] at hz
    simp [w,u,hz]
  have coeff (t : Bool) : r * w t 1 = 2 := by
    apply fixed_integer_constant expansion ind (w t) (w0 t)
    rw [← (prop t).2.2,fixed_restriction_dimension sd e]
    simp only [Fin.sum_univ_four,unit,gen,w,Int.cast_sub,Int.cast_natCast,mul_one,m,L,F]
  let s : Bool := decide (r = -1)
  let G := L (s,e 1)
  let n (z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ F G z
  have low (t : Bool) : 2 ≤ n (B t) := by
    have eq := coeff t
    change r*((m false 1 (B t):ℤ) - m true 1 (B t)) = 2 at eq
    change 2 ≤ m s 1 (B t)
    rcases rs with rfl | rfl <;> simp [s] at eq ⊢ <;> omega
  have norm := induction_gram_le_rank G (signed_invertible sd s inv)
  have rank : Fintype.card (SimpleClass (Cover sd)) = 8 := by
    rw [← Fintype.card_congr L,Fintype.card_prod,Fintype.card_bool,hr]
  rw [rank] at norm
  obtain ⟨pair,out⟩ := two_double_constituents n B low norm
  have Gne : G ≠ fusionUnitClass ℂ := by
    have ep := signedObjectIso sd false (fusionUnitClass ℂ) ≪≫ positiveUnitIso sd
    have unitClass : L (false,fusionUnitClass ℂ) = fusionUnitClass ℂ := by
      simpa [fusionUnitClass] using (SimpleClass.of_eq_iff.mpr ⟨ep⟩)
    exact fun h => gu (congrArg Prod.snd (L.injective (h.trans unitClass.symm)))
  let term (z : SimpleClass (Center (Cover sd))) := (n z:ℂ)*twistScalar ℂ R z*pivotalDimension ℂ P z.rep.1
  have moment : ∑ z, term z = 0 := by
    have trace := spherical_induction_firstIndicator P (coverPivotal_spherical sd) G Gne
    have moment := twist_moment_of_trace_zero ℂ R _ trace
    have eq (z : SimpleClass (Center (Cover sd))) :
        Module.finrank ℂ (z.rep ⟶ centralInductionObj ℂ G.rep) = n z :=
      adjoint_multiplicity ℂ (inductionAdjunction (C := Cover sd) ℂ).2 G z
    simpa only [eq,centerDimension_eq_pivotalDimension P R (centerBraidingTwist_induced P),term] using moment
  have value (t : Bool) : term (B t) = D := by
    simp only [term,pair,(prop t).2.1,(prop t).2.2,Nat.cast_ofNat,mul_one,D,R,P]; ring
  have diff : B false ≠ B true := B.injective.ne (by decide)
  have support : ∑ z, term z = term (B false) + term (B true) := by
    rw [← Finset.sum_pair diff]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
      have neq : z ≠ B false ∧ z ≠ B true := by simpa using hz
      simp [term,out z neq.1 neq.2])).symm
  rw [support,value,value] at moment
  have nz := sphericalGlobalDimension_ne_zero P (coverPivotal_spherical sd)
  rw [cover_dimension_eq_twice] at nz
  exact nz (by change 2 * D = 0; linear_combination moment)

end CatLib.RankFour
