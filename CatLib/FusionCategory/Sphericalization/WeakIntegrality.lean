/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:55:52 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.BalancedDimensions
public import CatLib.FusionRing.Dimension.SignedCharacter

/-! # Spherical descent for weakly integral fusion categories

All simple objects have canonical positive balanced lifts. An integral
global Frobenius–Perron dimension forces their dimensions to attain the
Frobenius–Perron bound. Equality eliminates the negative tensor channels.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CatLib CatLib.FusionCenter
namespace CatLib.BalancedCover
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Multiplicity of one sign in a simple fusion space. -/
def signMultiplicity (b : Bool) (i j l : SimpleClass C) : ℕ :=
  Module.finrank ℂ ((channelOperator (lift C l.rep)
    ((lift C i.rep).tensor (fourthDual_monoidal (C := C)) (lift C j.rep))).eigenspace (SphericalCover.signScalar b))

/-- The multiplicities in the two signs add to the original fusion coefficient. -/
theorem signMultiplicity_add (i j l : SimpleClass C) :
    signMultiplicity C false i j l + signMultiplicity C true i j l =
      fusionMultiplicity ℂ i.rep j.rep l.rep := by
  exact signed_multiplicities_add (lift C l.rep) ((lift C i.rep).tensor (fourthDual_monoidal (C := C)) (lift C j.rep))

/-- The signed fusion coefficients act on the scalar dimensions of the canonical
simple lifts. This identity precedes the existence of a pivot on the base. -/
theorem dimension_product (i j : SimpleClass C) :
    quantumDimension ℂ (lift C i.rep).1.hom * quantumDimension ℂ (lift C j.rep).1.hom =
      ∑ l : SimpleClass C, ((signMultiplicity C false i j l : ℂ) - signMultiplicity C true i j l) *
        quantumDimension ℂ (lift C l.rep).1.hom :=
  (quantumDimension_tensor ℂ (lift C i.rep).1.hom (lift C j.rep).1.hom).symm.trans
    (quantumDimension_eq_signed_sum (fun l => lift C l.rep)
      ((lift C i.rep).tensor (fourthDual_monoidal (C := C)) (lift C j.rep)))


/-- With no negative channels, the normalization is a pivotal structure on the base. -/
theorem positive_spherical_of_positive_channels
    (h : ∀ i j l, signMultiplicity C true i j l = 0) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ i : SimpleClass C,
      ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ) := by
  obtain ⟨p, hp⟩ := pivotal_of_vanishing_negative_channels _ (fourthDual_monoidal (C := C))
    (fun i => lift C i.rep) h
  let j := comparison (C := C)
  have ext (X : C) : p.iso.hom.app X = j.hom.app X := by
    apply hom_ext_from_simple ℂ
    intro i f
    exact (p.iso.hom.naturality f).trans (((hp i) =≫ (doubleDual C).map f).trans (j.hom.naturality f).symm)
  refine ⟨p, (fun X => ?_), fun i => ?_⟩
  swap
  · change ∃ a : ℝ, 0 < a ∧ quantumDimension ℂ (p.iso.hom.app i.rep) = (a : ℂ)
    rw [ext]
    exact positive_rep i
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := ℂ) X
  let (i : Fin n) : Simple (V i) := hV i
  have iso {A B : C} (u : A ≅ B) : p.dim A = p.dim B := pivotalDimension_iso p u
  rw [iso e, iso ((dualIso e).symm ≪≫ rightDualBiproductIso V)]
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm.injective
  change pivotalDimension ℂ p (⨁ V) = pivotalDimension ℂ p (⨁ fun i => (V i)ᘁ)
  rw [pivotalDimension_biproduct,pivotalDimension_biproduct]
  apply Finset.sum_congr rfl
  intro i _
  change quantumDimension ℂ (p.iso.hom.app (V i)) = quantumDimension ℂ (p.iso.hom.app ((V i)ᘁ : C))
  rw [ext, ext, show j.hom.app ((V i)ᘁ : C) = _ from comparison_mate (V i)]
  exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (balanced_simple (V i))

/-- Forget positivity in the spherical structure obtained from vanishing negative channels. -/
theorem spherical_of_positive_channels
    (h : ∀ i j l, signMultiplicity C true i j l = 0) : AdmitsSphericalStructure C := by
  obtain ⟨p,hs,_⟩ := positive_spherical_of_positive_channels C h
  exact ⟨p,hs⟩

/-- A weakly integral complex fusion category is spherical, including when duality
permutes its simple objects. -/
theorem spherical_of_weaklyIntegral (hi : IsWeaklyIntegralFusion (C := C) ℂ) :
    AdmitsSphericalStructure C := by
  classical
  let j := comparison (C := C)
  let a (i : SimpleClass C) := (quantumDimension ℂ (j.hom.app i.rep)).re
  have apos (i : SimpleClass C) : 0 < a i ∧ (a i : ℂ) = quantumDimension ℂ (j.hom.app i.rep) := by
    obtain ⟨r,hr,eq⟩ := positive_rep i
    change 0 < (quantumDimension ℂ (j.hom.app i.rep)).re ∧ _
    change quantumDimension ℂ (j.hom.app i.rep) = (r : ℂ) at eq
    simp [a,eq,hr]
  let N (i j l : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep l.rep
  let s (i j l : SimpleClass C) : ℤ := (signMultiplicity C false i j l : ℤ) - signMultiplicity C true i j l
  have bound (i j l) : |s i j l| ≤ (N i j l : ℤ) := by
    rw [abs_le]; dsimp [s,N]
    have add := signMultiplicity_add C i j l
    omega
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  have prod (i j) : d i * d j = ∑ k, (N i j k : ℝ) * d k := by
    dsimp [d,N]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity, zsmul_eq_mul]
  have mult (i j) : a i * a j = ∑ k, (s i j k : ℝ) * a k := by
    suffices hc : (a i : ℂ) * (a j : ℂ) = ∑ k, (s i j k : ℂ) * (a k : ℂ) by exact_mod_cast hc
    simp only [(apos _).2, s, Int.cast_sub, Int.cast_natCast]
    exact dimension_product C i j
  have hu : a (fusionUnitClass ℂ) = 1 := by
    let e := fusionUnitClassRepIso (C := C) ℂ
    have eq := quantumDimension_conjugate ℂ e _ _ (j.hom.naturality e.hom)
    have unit : quantumDimension ℂ (j.hom.app (𝟙_ C)) = 1 := by
      rw [show j.hom.app (𝟙_ C) = _ from comparison_unit]
      exact (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm leftQuantumTrace_doubleDualUnit).trans (map_one _)
    exact_mod_cast ((apos _).2.trans (eq.trans unit) : (a (fusionUnitClass ℂ) : ℂ) = 1)
  have ints (i : SimpleClass C) : IsIntegral ℤ (a i : ℂ) := by
    let X : Cover C := ⟨i.rep, lift C i.rep⟩
    rw [(apos i).2]
    exact (coverPivotal_dimension C X) ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) X
  obtain ⟨z,hz⟩ := hi
  have integer : ∑ i, d i^2 = (z : ℝ) := (ModularDimension.globalFPDim_of_character χ pos).symm.trans hz
  have q := dimension_quotient C (fun i => j.app i.rep)
  have base : categoricalDimOfIso ℂ (fun i : SimpleClass C => j.app i.rep) = ∑ i, (a i : ℂ)^2 := by
    have raw : categoricalDimOfIso ℂ (fun i : SimpleClass C => j.app i.rep) =
        ∑ i : SimpleClass C, squaredNormOfIso ℂ (j.app i.rep) := by
      unfold categoricalDimOfIso
      congr 1
      ext i
      simp
    rw [raw]
    apply Finset.sum_congr rfl
    intro i _
    rw [(apos i).2]
    exact squaredNorm_of_balanced ℂ (balanced_simple i.rep)
  rw [base, hz] at q
  have qr : IsIntegral ℤ (((∑ i, a i^2) / (z : ℝ) : ℝ) : ℂ) := by simpa using q
  have eq := SignedDimension.abs_eq_of_integral_quotient N s d bound pos prod a (fusionUnitClass ℂ) hu mult ints z integer qr
  have eq' (i) : a i = d i := (abs_of_pos (apos i).1).symm.trans (eq i)
  apply spherical_of_positive_channels
  intro i j l
  have zero : ∑ k, (((N i j k : ℝ) - (s i j k : ℝ)) * d k) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← prod]
    have m := mult i j
    simp only [eq'] at m
    exact sub_eq_zero.mpr m
  have nonneg (k) : 0 ≤ ((N i j k : ℝ) - (s i j k : ℝ)) * d k := by
    apply mul_nonneg _ (pos k).le
    exact sub_nonneg.mpr (by exact_mod_cast (le_abs_self _).trans (bound i j k))
  have sq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nonneg k)).mp zero l (Finset.mem_univ _)
  have equal := sub_eq_zero.mp ((mul_eq_zero.mp sq).resolve_right (pos l).ne')
  have equal' : (N i j l : ℤ) = s i j l := by exact_mod_cast equal
  have plus := signMultiplicity_add C i j l
  dsimp [N,s] at equal'
  omega

end CatLib.BalancedCover

-- Historical declaration names used by the paper readers.
namespace CatLib.RankFour.DualPairCover
export CatLib.BalancedCover (signMultiplicity signMultiplicity_add dimension_product
  spherical_of_positive_channels spherical_of_weaklyIntegral)
end CatLib.RankFour.DualPairCover
