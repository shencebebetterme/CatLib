/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:10:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRestriction.MatrixUnits

/-! # The index bound for a central subring -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.TransferRestriction
open CategoryTheory MonoidalCategory Limits Finset
open FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option quotPrecheck false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "T" => transferBasis p
local notation "Q" => univ.filter S.mem
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
local notation "tr" => underlyingPivotalTrace ℂ p U

variable {J : Type*} [Fintype J] [DecidableEq J] {B : Center C} [Simple B]
    (s : J → (B ⟶ centralInductionObj ℂ (𝟙_ C))) (r : J → (centralInductionObj ℂ (𝟙_ C) ⟶ B))
    (pair : ∀ j k, s j ≫ r k = if j = k then 𝟙 B else 0)
    (o : J)
local notation "m" => (Fintype.card J)
local notation "Y" => restrict S p (r o ≫ s o)
local notation "H" => (∑ j, (r j).f ≫ (s j).f)
local notation "P" => mask S
local notation "R" => (∑ j, (s j).f ≫ mask S ≫ (r j).f)
local notation "d" => pivotalDimension ℂ p B.1
local notation "w" => (∑ i ∈ Q, pivotalDimension ℂ p i.rep ^ 2)


variable {S p} (hc : Central S) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (pos : ∀ X : C, ∃ a : ℝ, 0 ≤ a ∧ σ (pivotalDimension ℂ p X) = a)

include pair o

omit [Simple B] [Fintype J] in
theorem restriction_trace : pivotalScalarTrace ℂ p U.1 (Y).f = d := by
  change tr Y = d
  rw [trace]
  change pivotalScalarTrace ℂ p U.1 ((r o).f ≫ (s o).f) = _
  rw [pivotalScalarTrace_cyclic, show (s o).f ≫ (r o).f = 𝟙 _ from
    congrArg (fun f : B ⟶ B => f.f) (diagonal s r pair o)]
  change quantumDimension ℂ (𝟙 _ ≫ _) = _
  rw [Category.id_comp]
  rfl

include pos hs hc

/-- The central subring dimension times the square of the multiplicity is
bounded by the mass K of any projector supporting all the compressed copies.
Taking the identity gives the usual bound by global dimension. -/
theorem index (V : B.1 ⟶ B.1) (idem : V ≫ V = V) (support : V ≫ R = R)
    {K : ℤ} (dim : pivotalScalarTrace ℂ p B.1 V * G = K * d)
    (nz : d ≠ 0) : (m : ℝ)^2 * (σ w).re ≤ K := by
  obtain ⟨c,act,sq⟩ := block_scalar p hc (s o) (r o) (diagonal s r pair o)
  have e : (Y).f ≫ (Y).f = c • (Y).f := congrArg (fun a : U ⟶ U => a.f) sq
  have ty := restriction_trace (S:=S) (p:=p) s r pair o
  have nc : c ≠ 0 := by
    intro z
    rw [z,zero_smul] at e
    exact nz (ty.symm.trans (square_zero p _ e))
  obtain ⟨a,ha,fa⟩ := compare p σ pos H (Y).f nc (full_idem s r pair) e
    (full_right s r o act) (full_left s r o hc act)
  rw [ty,full_trace p s r pair,map_sub,map_mul,map_mul,map_natCast] at fa
  have sr := slice_square s r pair o hc act
  have right : (R ≫ V) ≫ (R ≫ V) = c • (R ≫ V) := by
    rw [Category.assoc,← Category.assoc V,support,← Category.assoc,sr,Linear.smul_comp]
  obtain ⟨b,hb,fb⟩ := below p σ pos V (R ≫ V) nc idem right
    (by rw [← Category.assoc,support]) (by rw [Category.assoc,idem])
  rw [pivotalScalarTrace_cyclic ℂ p (R),support,map_sub,map_mul] at fb
  have f : K * σ d - (m : ℂ)^2 * σ w * σ d = b * σ G + a * m * σ w := by
    have h1 := congrArg σ dim
    have h2 := congrArg σ (slice_trace S p s r pair hs)
    simp only [map_mul,map_natCast,map_intCast] at h1 h2
    linear_combination -h1 + σ (c⁻¹)*h2 + σ G*fb + (m : ℂ)*σ w*fa
  obtain ⟨z,hz,dz⟩ := pos B.1
  have pz : 0 < z := lt_of_le_of_ne hz (fun eq => nz (σ.injective (by rw [dz,← eq,map_zero,
    Complex.ofReal_zero])))
  have total (F : Finset (SimpleClass C)) :
      ∃ q : ℝ, 0 ≤ q ∧ σ (∑ i ∈ F, pivotalDimension ℂ p i.rep^2) = q := by
    choose t _ ht using pos
    refine ⟨∑ i ∈ F, t i.rep^2,sum_nonneg (fun i _ => sq_nonneg _),?_⟩
    simp only [map_sum,map_pow,ht,Complex.ofReal_sum,Complex.ofReal_pow]
  obtain ⟨g,hg,fg⟩ := total univ
  obtain ⟨l,hl,fl⟩ := total Q
  rw [dz,fg,fl] at f
  rw [fl,Complex.ofReal_re]
  have ff : (K : ℝ)*z - (m : ℝ)^2*l*z = b*g + a*m*l := by exact_mod_cast f
  apply le_of_mul_le_mul_right _ pz
  exact sub_nonneg.mp (ff.symm ▸ (by positivity : 0 ≤ b*g+a*m*l))

end CatLib.InducedUnit.TransferRestriction
