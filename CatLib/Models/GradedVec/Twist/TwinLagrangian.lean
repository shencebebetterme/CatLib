/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:16:46 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinIsomorphism
public import CatLib.GroupTheory.TwinCochain
public import CatLib.GroupTheory.TwinMaximal
public import CatLib.FusionCategory.SubLagrangian

/-! # Lagrangian extensions with prescribed stabilizer

In the proof of *Twin Algebras*, Corollary II.12, a second extension
has the form L(H,ψ). We recover ψ on H itself from an arbitrary embedding,
including its basis scalars. The cyclic-quotient argument then identifies
any two such targets as algebra objects in the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedEtaleDatum
open CategoryTheory FusionCenter TwistedGradedVec
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (P D : TwistedEtaleDatum ω) (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

section
variable {P D} {y : G} {c : G → ℂˣ}

/-- Replacing the base block of L by yH and changing its bases by c gives
an isomorphic algebra, with product ψ(a,b) = c(a)c(b)γ_y(a,b)/c(ab). -/
theorem frameCochain_iso (d : D.F = D.H) {J : Subgroup G} (eq : J = D.supportAt y)
    (c : G → ℂˣ) : Nonempty (D.algebra h n ≅
      (D.frameCochain_assoc h eq.le c).fullSupport.algebra h n) := by
  let T := (D.frameCochain_assoc h eq.le c).fullSupport
  have st : J = D.stabilizerAt y := by rw [eq,supportAt,stabilizerAt,d]
  apply (D.lagrangian_iso_iff_conjugate T h n d rfl).mpr
  refine ⟨y,fun a => (c a)⁻¹,st,?_⟩
  intro a b ha hb
  have ma : a ∈ T.F := eq.ge ha
  have mb : b ∈ T.F := eq.ge hb
  rw [T.blockProduct_at_one n,T.mulCoeff_of_mem ma mb]
  change _ = _ * (c a * c b * D.blockProduct a b y / c (a*b))
  simp only [div_eq_mul_inv,mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

/-- When the marked target support is F, the target is the canonical cover
L(F,γ), irrespective of the chosen embedding of A. -/
theorem BlockEmbedding.iso_cover (e : P.BlockEmbedding D 1 y c) (d : D.F = D.H)
    (eq : D.supportAt y = P.F) : Nonempty (D.algebra h n ≅ P.cover.algebra h n) := by
  have st : P.F = D.stabilizerAt y := by rw [← eq,supportAt,stabilizerAt,d]
  apply (D.lagrangian_iso_iff_conjugate P.cover h n d rfl).mpr
  refine ⟨y,fun a => (c a)⁻¹,st,?_⟩
  intro a b ha hb
  have p := e.product ((P.active_identity a).mpr (eq.le ha)) ((P.active_identity b).mpr (eq.le hb))
  change _ = _ * P.blockProduct a b 1
  apply Additive.ofMul.injective
  have w := congrArg Additive.ofMul p
  simp only [ofMul_mul,ofMul_inv] at w ⊢
  linear_combination (norm := abel) -w

/-- When the marked support is all of H, the target is a full-support
algebra whose cochain extends both γ and the partially specified action. -/
theorem BlockEmbedding.exists_compatibleExtension (e : P.BlockEmbedding D 1 y c)
    (d : D.F = D.H) (eq : D.supportAt y = P.H) :
    ∃ (ψ : P.H → P.H → ℂˣ) (hψ : IsSubgroupAlgebraCochain ω P.H ψ),
      P.CompatibleExtension ψ ∧ Nonempty (D.algebra h n ≅ hψ.fullSupport.algebra h n) :=
  ⟨_,D.frameCochain_assoc h eq.ge c,e.compatibleExtension n eq.ge,frameCochain_iso h n d eq.symm c⟩

/-- Changes of basis ψ(a,b) ↦ c(a)c(b)ψ(a,b)/c(ab) give isomorphisms
of full-support algebras on the same subgroup. -/
theorem fullSupport_iso_of_gauge {H : Subgroup G} {γ ψ : H → H → ℂˣ}
    (hγ : IsSubgroupAlgebraCochain ω H γ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
    (f : H → ℂˣ) (gauge : ∀ a b, γ a b * f (a*b) = f a * f b * ψ a b) :
    Nonempty (hγ.fullSupport.algebra h n ≅ hψ.fullSupport.algebra h n) := by
  let S := hγ.fullSupport
  let T := hψ.fullSupport
  apply (S.lagrangian_iso_iff_conjugate T h n rfl rfl).mpr
  let g (a : G) := if ha : a ∈ H then f ⟨a,ha⟩ else 1
  refine ⟨1,g,(S.stabilizerAt_one).symm,?_⟩
  intro a b ha hb
  have ma : a ∈ H := (S.active_identity a).mp ha
  have mb : b ∈ H := (S.active_identity b).mp hb
  rw [S.blockProduct_at_one n,T.blockProduct_at_one n,S.mulCoeff_of_mem ma mb,
    T.mulCoeff_of_mem ma mb]
  simp only [g,dite_eq_left ma,dite_eq_left mb,dite_eq_left (H.mul_mem ma mb)]
  exact gauge ⟨a,ma⟩ ⟨b,mb⟩

theorem CompatibleExtension.iso [IsCyclic (P.H ⧸ P.F.subgroupOf P.H)]
    {γ ψ : P.H → P.H → ℂˣ} (p : P.CompatibleExtension γ) (q : P.CompatibleExtension ψ)
    (hγ : IsSubgroupAlgebraCochain ω P.H γ) (hψ : IsSubgroupAlgebraCochain ω P.H ψ) :
    Nonempty (hγ.fullSupport.algebra h n ≅ hψ.fullSupport.algebra h n) := by
  obtain ⟨f,_,gauge⟩ := p.exists_gauge q hγ hψ
  exact fullSupport_iso_of_gauge h n hγ hψ f gauge

end

/-- An algebra is sub-Lagrangian if it is maximal among non-Lagrangian
connected étale algebras in the embedding order. -/
abbrev IsSubLagrangian : Prop := IsSubLagrangianAlgebra ℂ (P.algebra h n)

/-- An intermediate subgroup F ≤ K ≤ H would give the intermediate
condensable algebra A(K,F,γ,R|K). -/
theorem IsSubLagrangian.no_intermediate (s : P.IsSubLagrangian h n)
    (K : Subgroup G) (le : P.F ≤ K) (sub : K ≤ P.H) : K = P.F ∨ K = P.H := by
  by_cases eq : K = P.F
  · exact Or.inl eq
  let T := P.restrictStabilizer K le sub
  have ne : ¬ IsLagrangianAlgebra ℂ (T.algebra h n).X := by
    rw [T.lagrangian_iff]
    exact Ne.symm eq
  obtain ⟨i⟩ := s.maximal _ (T.connectedEtale h n) ne ⟨(P.restrictStabilizer_embedding n K le sub).hom h n⟩
  exact Or.inr (Subgroup.eq_of_le_of_card_ge sub (card_eq_of_iso h n i).1.le)

/-- The only possible targets of Lagrangian embeddings are L(F,γ) and
L(H,ψ), where ψ simultaneously extends γ and R. -/
theorem IsSubLagrangian.classify (s : P.IsSubLagrangian h n)
    (B : Mon (Center (TwistedGradedVec ω h))) (lag : IsLagrangianAlgebra ℂ B.X)
    (m : Nonempty (P.algebra h n ⟶ B)) :
    Nonempty (B ≅ P.cover.algebra h n) ∨
    ∃ (ψ : P.H → P.H → ℂˣ) (hψ : IsSubgroupAlgebraCochain ω P.H ψ),
      P.CompatibleExtension ψ ∧ Nonempty (B ≅ hψ.fullSupport.algebra h n) := by
  obtain ⟨K,γ,hγ,⟨i⟩⟩ := (lagrangian_iff_fullSupport h n B).mp lag
  let T := hγ.fullSupport
  obtain ⟨m⟩ := m
  obtain ⟨y,c,e⟩ := exists_targetBlock (m ≫ i.hom)
  have le : P.F ≤ T.supportAt y := by rw [← P.supportAt_one]; exact e.support
  have sub : T.supportAt y ≤ P.H := by rw [← P.stabilizerAt_one]; exact e.stabilizer
  rcases s.no_intermediate P h n _ le sub with eq | eq
  · obtain ⟨j⟩ := e.iso_cover h n rfl eq
    exact Or.inl ⟨i ≪≫ j⟩
  · obtain ⟨ψ,hψ,p,⟨j⟩⟩ := e.exists_compatibleExtension h n rfl eq
    exact Or.inr ⟨ψ,hψ,p,⟨i ≪≫ j⟩⟩

end CatLib.TwistedEtaleDatum
