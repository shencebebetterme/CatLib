/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Duality

/-! # Decomposition of a tensor product of simple lines

A simple output occurs once for each allowed channel. In its canonical basis,
double braiding is diagonal, with eigenvalue the product of the two exchange phases.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.FusionChannels

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (N : FusionChannels I)

/-- The tensor of the basis vectors of two simple lines, in output degree `c`. -/
def lineTensorGenerator (a b c : I) : Fiber (N.tensor (GradedVec.line k a) (GradedVec.line k b)) c :=
  N.pure _ _ a b c (lineOne a) (lineOne b)

/-- Include the simple summand of degree `c`. A forbidden channel gives the zero map. -/
def lineIncl (a b c : I) : GradedVec.line k c ⟶ N.tensor (GradedVec.line k a) (GradedVec.line k b) :=
  hom fun d ↦ if h : d = c then by
    subst d
    exact (LinearMap.proj ⟨rfl⟩).smulRight (N.lineTensorGenerator a b c)
  else 0

/-- Extract the coefficient of the simple summand of degree `c`. -/
def lineProj (a b c : I) : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ GradedVec.line k c :=
  hom fun d ↦ N.desc _ _ d fun i j ↦
    if hi : a = i then if hj : b = j then
      (LinearMap.proj ⟨hi⟩).smulRight
        ((LinearMap.proj ⟨hj⟩).smulRight (fun _ ↦ (1 : k)))
    else 0 else 0

@[simp] theorem lineIncl_generator (a b c : I) :
    component (N.lineIncl a b c) c (lineOne (k := k) c) = N.lineTensorGenerator a b c := by
  simp [lineIncl]
  exact one_smul k (N.lineTensorGenerator a b c)

@[simp] theorem lineProj_generator (a b c : I) (h : N.allows a b c) :
    component (N.lineProj a b c) c (N.lineTensorGenerator a b c) = lineOne (k := k) c := by
  simp [lineProj, lineTensorGenerator, h]
  funext z
  change (1 : k) * (1 * 1) = 1
  simp

/-- Projection after inclusion acts as the identity on allowed outputs and zero otherwise. -/
theorem lineIncl_proj (a b c : I) :
    N.lineIncl (k := k) a b c ≫ N.lineProj a b c =
      if N.allows a b c then 𝟙 _ else 0 := by
  apply from_line_ext
  by_cases h : N.allows a b c
  · simp [h]
  · simp [h, lineTensorGenerator, pure]

/-- To test a map on a product of two simple lines, it suffices to test the
canonical basis vector in each admissible output degree. -/
theorem lineTensor_hom_ext {a b : I} {X : GradedVec k I}
    {f g : N.tensor (GradedVec.line k a) (GradedVec.line k b) ⟶ X}
    (h : ∀ c, N.allows a b c → component f c (N.lineTensorGenerator a b c) =
      component g c (N.lineTensorGenerator a b c)) : f = g := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro i j hij u v
  by_cases hi : a = i
  · subst i
    by_cases hj : b = j
    · subst j
      have hu : u = u ⟨rfl⟩ • lineOne (k := k) a := by funext z; exact (mul_one _).symm
      have hv : v = v ⟨rfl⟩ • lineOne (k := k) b := by funext z; exact (mul_one _).symm
      rw [hu, hv]
      simpa only [map_smul, LinearMap.smul_apply, lineTensorGenerator] using
        congrArg (fun w ↦ v ⟨rfl⟩ • u ⟨rfl⟩ • w) (h c hij)
    · have hv : v = 0 := @Subsingleton.elim _ (GradedVec.line_off k hj) _ _
      simp [hv]
  · have hu : u = 0 := @Subsingleton.elim _ (GradedVec.line_off k hi) _ _
    simp [hu]

omit [Fintype I] [DecidableEq I] in
private theorem component_sum_apply {J : Type*} (s : Finset J) {X Y : GradedVec k I}
    (f : J → (X ⟶ Y)) (c : I) (x : Fiber X c) :
    component (∑ j ∈ s, f j) c x = ∑ j ∈ s, component (f j) c x := by
  classical
  induction s using Finset.induction_on <;> simp_all

/-- The double braiding of two lines is the sum of the channel projections,
weighted by the eigenvalues of monodromy. -/
theorem crossing_line_decomposition (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (a b : I) :
    N.crossingHom R (GradedVec.line k a) (GradedVec.line k b) ≫ N.crossingHom R _ _ =
      ∑ c, (R a b c * R b a c) • (N.lineProj a b c ≫ N.lineIncl a b c) := by
  apply N.lineTensor_hom_ext
  intro c hc
  rw [component_sum_apply, Finset.sum_eq_single c]
  · simp only [component_smul_apply, component_comp, N.lineProj_generator a b c hc, lineIncl_generator]
    simp [lineTensorGenerator, N.crossingHom_pure symm, smul_smul]
  · intro i _ hi
    have hz : component (N.lineProj a b i) c (N.lineTensorGenerator a b c) = 0 :=
      @Subsingleton.elim _ (GradedVec.line_off k hi) _ _
    simp [hz]
  · simp

end CatLib.FusionChannels

/-! ## Products of simple lines with one or two summands -/

open CategoryTheory.Limits

namespace CatLib.FusionChannels
variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] (N : FusionChannels I)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Projection onto a different output degree annihilates the channel generator. -/
theorem lineProj_generator_off (a b : I) {i j : I} (h : i ≠ j) :
    component (N.lineProj (k := k) a b i) j (N.lineTensorGenerator a b j) = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off k h) _ _

/-- If two simple lines have exactly two distinct output channels, their tensor
product is the biproduct of the two corresponding lines. Its two projections
extract the coefficients in those channels. -/
def lineTensorIsoBiprod (a b i j : I) (distinct : i ≠ j)
    (outputs : ∀ c, N.allows a b c ↔ c = i ∨ c = j) :
    N.tensor (GradedVec.line k a) (GradedVec.line k b) ≅ GradedVec.line k i ⊞ GradedVec.line k j := by
  have hi := (outputs i).mpr (Or.inl rfl)
  have hj := (outputs j).mpr (Or.inr rfl)
  let cone : BinaryBicone (GradedVec.line k i) (GradedVec.line k j) :=
    { pt := N.tensor (GradedVec.line k a) (GradedVec.line k b)
      fst := N.lineProj a b i
      snd := N.lineProj a b j
      inl := N.lineIncl a b i
      inr := N.lineIncl a b j
      inl_fst := by rw [N.lineIncl_proj, ite_eq_left hi]
      inr_snd := by rw [N.lineIncl_proj, ite_eq_left hj]
      inl_snd := from_line_ext (by simp [N.lineProj_generator_off a b distinct.symm])
      inr_fst := from_line_ext (by simp [N.lineProj_generator_off a b distinct]) }
  apply biprod.uniqueUpToIso _ _ (b := cone)
  apply isBinaryBilimitOfTotal
  apply N.lineTensor_hom_ext
  intro c hc
  rcases (outputs c).mp hc with rfl | rfl
  · simp [cone, N.lineProj_generator a b _ hi, N.lineProj_generator_off a b distinct.symm]
  · simp [cone, N.lineProj_generator a b _ hj, N.lineProj_generator_off a b distinct]

/-- A unique output channel identifies the product of two simple lines with its output line. -/
def lineTensorIsoOfUnique (a b c : I) (outputs : ∀ d, N.allows a b d ↔ d = c) :
    N.tensor (GradedVec.line k a) (GradedVec.line k b) ≅ GradedVec.line k c where
  hom := N.lineProj a b c
  inv := N.lineIncl a b c
  hom_inv_id := by
    apply N.lineTensor_hom_ext
    intro d hd
    obtain rfl := (outputs d).mp hd
    simp [hd]
  inv_hom_id := by
    rw [N.lineIncl_proj, ite_eq_left ((outputs c).mpr rfl)]

end CatLib.FusionChannels
