/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Sphericalization.Rules

public import CatLib.Classification.RankThree.SphericalCover.SignedRatio
public import CatLib.FusionCategory.Center.InducedUnitCharacters

/-! # The six formal-codegree projectors of the spherical cover -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.RankTwo CatLib.SelfDualSphericalization CatLib.CharacterProjector
open IntermediateField Matrix
open scoped Matrix IntermediateField
namespace CatLib.RankThree
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] forgetMonoidal centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
  [Fintype (SimpleClass (Cover sd))]

export CatLib.SelfDualSphericalization (coverFusionMultiplicity_comm)

include hu in
/-- The unsigned positive character and the signed pivotal character have
three distinct Galois conjugates each. Their values on the sign unit
separate the two families. -/
theorem six_cover_characters (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let f := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let K := ℚ⟮f⟯
    let a := liftDimension sd e
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    ∃ χ : Bool × Fin 3 → GrothendieckRing (Cover sd) →+* ℂ,
      (∀ t (i : SimpleClass (Cover sd)), χ t (GrothendieckRing.of (i.repᘁ : Cover sd)) = χ t (GrothendieckRing.of i.rep)) ∧
      (∀ t u, t ≠ u → ∃ j : SimpleClass (Cover sd), χ t (GrothendieckRing.of j.rep) ≠ χ u (GrothendieckRing.of j.rep)) ∧
      (∀ t, codegree (χ t) ≠ 0) ∧
      (∀ (b : Bool) (i : Fin 3), codegree (χ (b,i)) = 2 * τ i (if b then a ⬝ᵥ a else f)) := by
  intro f K a σ τ hτ
  classical
  let F := SphericalCover.forget (SphericalCover.fourthSquare (comparison sd))
  obtain ⟨hl,hc'⟩ := forgetExact sd
  let t := comparison sd
  let : Abelian (SphericalCover (SphericalCover.fourthSquare t)) := SphericalCover.coverAbelian t
  have : (SphericalCover.forget (SphericalCover.fourthSquare t)).PreservesMonomorphisms :=
    inferInstanceAs F.PreservesMonomorphisms
  obtain ⟨χ₀,h₀⟩ := exists_positive_grothendieck_character (C := C)
  let Fχ := ModularDimension.pullCharacter F χ₀
  let posχ := Complex.ofRealHom.comp Fχ
  let p := coverPivotal sd
  let negχ := pivotalCharacter p
  let χ (t : Bool × Fin 3) := (τ t.2).toRingHom.comp (if t.1 then negχ else posχ)
  have row (b : Bool) (j : SimpleClass C) :
      Fχ (GrothendieckRing.of ((simpleClasses sd) (b,j)).rep) = χ₀ (GrothendieckRing.of j.rep) := by
    have val (X : Cover sd) : Fχ (GrothendieckRing.of X) = χ₀ (GrothendieckRing.of X.obj) :=
      GrothendieckRing.lift_of ..
    exact (val _).trans (congrArg χ₀ (GrothendieckRing.of_iso (F.mapIso (SphericalCover.signedRepIso t b j))))
  have pos (j : SimpleClass (Cover sd)) : 0 < Fχ (GrothendieckRing.of j.rep) := by
    obtain ⟨⟨b,j⟩,rfl⟩ := (simpleClasses sd).surjective j
    rw [row]
    exact h₀ j
  have fp : codegree posχ = 2 * f := by
    have eq := congrArg Complex.ofReal (ModularDimension.globalFPDim_of_character Fχ pos)
    rw [globalFPDim_twice sd] at eq
    simpa [posχ,codegree,f] using eq.symm
  have dim : codegree negχ = 2 * (a ⬝ᵥ a) := by
    simpa [negχ,codegree,p,a] using signedGlobalDimension sd e
  have val (b : Bool) (i : Fin 3) :
      codegree (χ (b,i)) = 2 * τ i (if b then a ⬝ᵥ a else f) := by
    have changeChar (α : GrothendieckRing (Cover sd) →+* ℂ) :
        codegree ((τ i).toRingHom.comp α) = τ i (codegree α) := by simp [codegree]
    cases b <;> simp only [χ, Bool.false_eq_true, ite_false, ite_true, changeChar, fp, dim, map_mul, map_ofNat]
  have fn : f ≠ 0 := by
    have hpos : 0 < fusionGlobalFPDim (C := C) ℂ := by
      rw [ModularDimension.globalFPDim_of_character χ₀ h₀]
      exact Finset.sum_pos (fun i _ => sq_pos_of_pos (h₀ i)) (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass ℂ⟩)
    dsimp only [f]
    exact_mod_cast hpos.ne'
  have δn : a ⬝ᵥ a ≠ 0 := liftDimension_dot_ne_zero sd e
  have a₀ : a 0 = 1 := liftDimension_unit sd e hu
  have gp : χ₀ (GrothendieckRing.of (e 0).rep) = 1 := by
    rw [hu, GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ), GrothendieckRing.of_unit, map_one]
  let l (b : Bool) (j : Fin 3) := (simpleClasses sd) (b,e j)
  have atPlus (i : Fin 3) (b : Bool) (j : Fin 3) :
      χ (false,i) (GrothendieckRing.of (l b j).rep) = τ i (χ₀ (GrothendieckRing.of (e j).rep) : ℂ) := by
    change τ i (Fχ (GrothendieckRing.of ((simpleClasses sd) (b,e j)).rep) : ℂ) = _
    rw [row]
  have atMinus (i : Fin 3) (b : Bool) (j : Fin 3) :
      χ (true,i) (GrothendieckRing.of (l b j).rep) = τ i (if b then -a j else a j) := by
    change τ i (negχ (GrothendieckRing.of ((simpleClasses sd) (b,e j)).rep)) = _
    simp only [negχ, pivotalCharacter_of, p, signedSimple_dimension, a]
  refine ⟨χ, fun i j => congrArg (χ i) (GrothendieckRing.of_iso (cover_selfDual sd j.rep).some.symm),
    ?_, ?_, val⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ ne
    by_contra! eq
    cases b <;> cases c
    · have he := congrArg (fun z : SimpleClass (Cover sd) → ℂ => ∑ t, z t^2) (funext eq)
      change codegree (χ (false,i)) = codegree (χ (false,j)) at he
      rw [val,val] at he
      apply ne
      exact Prod.ext rfl (Parameters.distinct_cubic_conjugates σ τ hτ (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) he))
    · have he := eq (l true 0)
      rw [atPlus, atMinus, gp, a₀] at he
      norm_num at he
    · have he := eq (l true 0)
      rw [atMinus, atPlus, gp, a₀] at he
      norm_num at he
    · apply ne
      apply congrArg (Prod.mk true)
      apply σ.injective
      have gen : K = adjoin ℚ (Set.range a) := (liftDimensionField_eq_fp sd e hu P hc ht).1.symm
      apply algHom_ext_of_eq_adjoin ℚ gen
      rintro x ⟨w,rfl⟩
      let u : K := ⟨a w, by rw [gen]; exact subset_adjoin ℚ _ ⟨w,rfl⟩⟩
      have he := eq (l false w)
      rw [atMinus,atMinus] at he
      exact (hτ i u).symm.trans (he.trans (hτ j u))
  · rintro ⟨b,i⟩
    rw [val]
    exact mul_ne_zero (by norm_num) ((_root_.map_ne_zero _).mpr (by cases b <;> assumption))

open Polynomial

/-- The three embeddings of an unsigned cubic codegree give reciprocal
squares summing to the unsigned mass in equation (2.8). -/
theorem Parameters.conjugate_codegree_mass (P : Parameters) {f : ℂ}
    (root : aeval f (P.codegreePolynomial.map (Int.castRingHom ℚ)) = 0)
    (σ : Fin 3 ≃ (ℚ⟮f⟯ →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ))
    (hτ : ∀ i (x : ℚ⟮f⟯), τ i x = σ i x) :
    (∑ i, (τ i f)⁻¹ ^ 2) = 1 - 2*(P.b:ℂ)/P.c := by
  let g (i : Fin 3) := τ i f
  have orig : f^3 - (P.b:ℂ)*f^2 + (P.c:ℂ)*f - (P.c:ℂ) = 0 := by
    simpa [Parameters.codegreePolynomial] using root
  have val (i) : g i ^ 3 - (P.b:ℂ)*g i ^ 2 + (P.c:ℂ)*g i - (P.c:ℂ) = 0 := by
    simpa [g] using congrArg (τ i) orig
  have inj : Function.Injective g := Parameters.distinct_cubic_conjugates σ τ hτ
  have pair (i j) (ne : i ≠ j) :
      g i^2 + g i*g j + g j^2 - (P.b:ℂ)*(g i+g j) + (P.c:ℂ) = 0 := by
    apply (mul_eq_zero.mp (show (g i-g j)*(g i^2 + g i*g j + g j^2 -
      (P.b:ℂ)*(g i+g j) + (P.c:ℂ)) = 0 by linear_combination val i - val j)).resolve_left
    exact sub_ne_zero.mpr (inj.ne ne)
  have p01 := pair 0 1 (by decide)
  have p02 := pair 0 2 (by decide)
  have trace : g 0 + g 1 + g 2 = (P.b:ℂ) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (g 1 - g 2)*(g 0+g 1+g 2-(P.b:ℂ)) = 0 by
      linear_combination p01 - p02)).resolve_left
    exact sub_ne_zero.mpr (inj.ne (by decide))
  have pairs : g 0*g 1 + g 0*g 2 + g 1*g 2 = (P.c:ℂ) := by
    linear_combination (g 0+g 1)*trace - p01
  have prod : g 0*g 1*g 2 = (P.c:ℂ) := by
    linear_combination val 0 - g 0^2*trace + g 0 * pairs
  have posc : 0 < P.c := by
    have b9 : 9 ≤ P.b := by rw [P.b_eq]; nlinarith [sq_nonneg ((P.l:ℤ)+P.m),sq_nonneg ((P.k:ℤ)+P.n)]
    linarith [P.c_lower]
  have nonzero : f ≠ 0 := by
    intro z
    simp [z, (show (P.c:ℂ) ≠ 0 by exact_mod_cast posc.ne')] at orig
  have nz (i) : g i ≠ 0 := (_root_.map_ne_zero _).mpr nonzero
  have invsum : (g 0)⁻¹ + (g 1)⁻¹ + (g 2)⁻¹ = 1 := by
    field_simp [nz]
    linear_combination pairs - prod
  change (∑ i, (g i)⁻¹^2) = _
  rw [Fin.sum_univ_three, ← trace, ← prod]
  calc
    _ = ((g 0)⁻¹+(g 1)⁻¹+(g 2)⁻¹)^2 - 2*(g 0+g 1+g 2)/(g 0*g 1*g 2) := by
      field_simp [nz]
      ring
    _ = _ := by rw [invsum,one_pow]

variable [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]

include hu in
/-- The six central constituents of induction of the unit have dimensions
δ/fᵢ and δ/gᵢ, with i running through the three cubic embeddings. -/
theorem signedInducedUnitSpectrum (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let f := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let K := ℚ⟮f⟯
    let a := liftDimension sd e
    let δ := a ⬝ᵥ a
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    ∃ B : Bool × Fin 3 ≃ ↥(inducedUnitSupport (C := Cover sd)), ∀ (b : Bool) (i : Fin 3),
      pivotalDimension ℂ (coverPivotal sd) (B (b,i)).1.rep.1 = δ / τ i (if b then δ else f) := by
  intro f K a δ σ τ hτ
  obtain ⟨χ,dual,distinct,nz,codeg⟩ := six_cover_characters sd e hu P hc ht σ τ hτ
  let lab : Bool × Fin 3 ≃ SimpleClass (Cover sd) :=
    (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  obtain ⟨B,dim⟩ := InducedUnit.constituents_of_characters (coverPivotal sd) (coverPivotal_spherical sd)
    (coverFusionMultiplicity_comm sd) χ (Fintype.card_congr lab) dual distinct nz
  refine ⟨B, fun b i => ?_⟩
  rw [dim, signedGlobalDimension sd e, codeg]
  exact mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)

include hu in
/-- The unnormalized squared dimensions of the six constituents of I(1)
sum to δ²(u+v), the first half of the forced sector in Lemma 3.1. -/
theorem signedInducedUnit_mass (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let f := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let K := ℚ⟮f⟯
    let a := liftDimension sd e
    let δ := a ⬝ᵥ a
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    (∑ b ∈ inducedUnitSupport (C := Cover sd), pivotalDimension ℂ (coverPivotal sd) b.rep.1 ^ 2) =
      δ^2 * (1-2*(P.b:ℂ)/P.c + (∑ i, (τ i δ)⁻¹^2)) := by
  intro f K a δ σ τ hτ
  obtain ⟨B,dim⟩ := signedInducedUnitSpectrum sd e hu P hc ht σ τ hτ
  rw [Finset.sum_subtype (inducedUnitSupport (C := Cover sd)) (fun _ => Iff.rfl), ← Equiv.sum_comp B,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [dim, ite_true, Bool.false_eq_true, ite_false, div_eq_mul_inv, mul_pow, ← Finset.mul_sum]
  rw [P.conjugate_codegree_mass (fp_codegree_root e P ht) σ τ hτ]
  ring

include hu in
/-- With the center weights used in the cubic moment argument, I(1)
contributes one quarter of the sum of the signed and unsigned masses. -/
theorem signedInducedUnit_weight (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let f := (fusionGlobalFPDim (C := C) ℂ : ℂ)
    let K := ℚ⟮f⟯
    let δ := liftDimension sd e ⬝ᵥ liftDimension sd e
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    (∑ b ∈ inducedUnitSupport (C := Cover sd), centerWeight (coverPivotal sd) b) =
      (1-2*(P.b:ℂ)/P.c + (∑ i, (τ i δ)⁻¹^2))/4 := by
  intro f K δ σ τ hτ
  simp only [centerWeight, div_pow, ← Finset.sum_div]
  rw [signedInducedUnit_mass sd e hu P hc ht σ τ hτ, signedGlobalDimension sd e]
  let mass := 1-2*(P.b:ℂ)/P.c + (∑ i, (τ i δ)⁻¹^2)
  change δ^2 * mass / (2*δ)^2 = mass/4
  have nz : δ ≠ 0 := liftDimension_dot_ne_zero sd e
  field_simp [nz]
  ring

include hu in
/-- The dimension of every induced-unit constituent remains positive under
each automorphism of the complex numbers. -/
theorem signedInducedUnit_totallyPositive (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n)
    (γ : ℂ ≃+* ℂ) (b : SimpleClass (Center (Cover sd))) (hb : b ∈ inducedUnitSupport) :
    0 < (γ (pivotalDimension ℂ (coverPivotal sd) b.rep.1)).re := by
  let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
  obtain ⟨field,dg⟩ := liftDimensionField_eq_fp sd e hu P hc ht
  have deg : Module.finrank ℚ K = 3 := by
    change Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ = 3
    rw [← field]; exact dg
  obtain ⟨σ,τ,hτ,_⟩ := three_complex_lifts K deg
  obtain ⟨χ,dual,distinct,nz,_⟩ := six_cover_characters sd e hu P hc ht σ τ hτ
  let lab : Bool × Fin 3 ≃ SimpleClass (Cover sd) :=
    (Equiv.prodCongr (Equiv.refl Bool) e).trans (simpleClasses sd)
  let p := coverPivotal sd
  have sph := coverPivotal_spherical sd
  obtain ⟨B,dim⟩ := InducedUnit.constituents_of_characters p sph
    (coverFusionMultiplicity_comm sd) χ (Fintype.card_congr lab) dual distinct nz
  have every (b : ↥(inducedUnitSupport (C := Cover sd))) :
      0 < (γ (pivotalDimension ℂ p b.1.rep.1)).re := by
    obtain ⟨j,rfl⟩ := B.surjective b
    rw [dim]
    have Dpos := InducedUnit.codegree_galois_positive (pivotalCharacter p) (fun i => by
      simp only [pivotalCharacter_of]
      exact congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm (sph i.rep).symm) γ
    have cpos := InducedUnit.codegree_galois_positive (χ j) (dual j) γ
    have D : codegree (pivotalCharacter p) = ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep^2 := by
      simp [codegree]
    rw [← D, map_div₀]
    rw [← Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr Dpos.2),
      ← Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr cpos.2), ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_pos Dpos.1 cpos.1
  exact every ⟨b,hb⟩

include hu in
/-- Every simple constituent of the induced unit has positive real
underlying pivotal dimension. -/
theorem signedInducedUnit_positive (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n)
    (b : SimpleClass (Center (Cover sd))) (hb : b ∈ inducedUnitSupport) :
    0 < (pivotalDimension ℂ (coverPivotal sd) b.rep.1).re :=
  signedInducedUnit_totallyPositive sd e hu P hc ht (RingEquiv.refl ℂ) b hb

end CatLib.RankThree
