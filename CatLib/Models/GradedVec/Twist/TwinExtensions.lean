/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:19:47 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.TwinLagrangian

/-! # Counting Lagrangian extensions in the twisted graded center

Gai, Schäfer-Nameki and Warman, *Twin Algebras*, Corollary II.12.
The class of L(F,γ) is always present. A second class exists precisely
when the product and action on F extend to a trivialization on H.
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

/-- A compatible trivialization ψ on H supplies the actual embedding
A(H,F) → L(H,ψ), by the first inclusion of Proposition II.11. -/
theorem CompatibleExtension.embedding {ψ : P.H → P.H → ℂˣ}
    (e : P.CompatibleExtension ψ) (hψ : IsSubgroupAlgebraCochain ω P.H ψ) :
    Nonempty (P.algebra h n ⟶ hψ.fullSupport.algebra h n) := by
  let T := hψ.fullSupport
  apply (P.hom_iff_blockEmbedding T h n).mpr
  refine ⟨1,_,P.embedding_of_restriction T n le_rfl P.le ?_ ?_⟩
  · intro a b ha hb
    rw [T.mulCoeff_of_mem (P.le ha) (P.le hb)]
    exact (e.product ⟨a,P.le ha⟩ ⟨b,P.le hb⟩ ha hb).symm
  · intro t a ht ha
    let x : P.H := ⟨t,ht⟩
    let z : P.H := ⟨a,P.le ha⟩
    rw [T.transportCoeff_of_mem ht (P.le ha)]
    exact (e.crossing x z (rightConjugation x z) ha (by simp [rightConjugation,mul_assoc])).symm

/-- An H-supported extension is distinct from the canonical F-supported
one whenever F < H, even after forgetting the base algebra. -/
theorem cover_ne_fullSupport (ne : P.F ≠ P.H) {ψ : P.H → P.H → ℂˣ}
    (hψ : IsSubgroupAlgebraCochain ω P.H ψ) :
    P.cover.algebraClass h n ≠ hψ.fullSupport.algebraClass h n := by
  intro eq
  obtain ⟨i⟩ := (CondensableAlgebraClass.of_eq_of_iff
    (P.cover.connectedEtale h n) (hψ.fullSupport.connectedEtale h n)).mp eq
  exact ne (Subgroup.eq_of_le_of_card_ge P.le
    (card_eq_of_iso (P := P.cover) (D := hψ.fullSupport) h n i).1.ge)

local notation "Exts" => lagrangianExtensions ℂ (P.algebra h n)

theorem cover_mem_extensions : P.cover.algebraClass h n ∈ Exts :=
  ⟨P.cover.algebra h n,(P.cover.lagrangian_iff h n).mpr rfl,⟨P.inclusion h n⟩,rfl⟩

/-- When ψ exists, the two classes are exactly [L(F,γ)] and [L(H,ψ)]. -/
theorem IsSubLagrangian.extensions_pair (s : P.IsSubLagrangian h n)
    {ψ : P.H → P.H → ℂˣ} (hψ : IsSubgroupAlgebraCochain ω P.H ψ)
    (p : P.CompatibleExtension ψ) :
    Exts = {P.cover.algebraClass h n,hψ.fullSupport.algebraClass h n} := by
  let := P.quotient_isCyclic_of_no_intermediate (s.no_intermediate P h n)
  ext b
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨B,lag,m,rfl⟩
    rcases s.classify P h n B lag m with i | ⟨φ,hφ,q,⟨j⟩⟩
    · exact Or.inl ((CondensableAlgebraClass.of_eq_of_iff lag.1
        (P.cover.connectedEtale h n)).mpr i)
    · obtain ⟨i⟩ := q.iso h n p hφ hψ
      exact Or.inr ((CondensableAlgebraClass.of_eq_of_iff lag.1
        (hψ.fullSupport.connectedEtale h n)).mpr ⟨j ≪≫ i⟩)
  · rintro (rfl | rfl)
    · exact P.cover_mem_extensions h n
    · exact ⟨_,(hψ.fullSupport.lagrangian_iff h n).mpr rfl,p.embedding P h n hψ,rfl⟩

/-- In the absence of a compatible ψ, only the canonical extension survives. -/
theorem IsSubLagrangian.extensions_singleton (s : P.IsSubLagrangian h n)
    (no : ¬ ∃ ψ, IsSubgroupAlgebraCochain ω P.H ψ ∧ P.CompatibleExtension ψ) :
    Exts = {P.cover.algebraClass h n} := by
  ext b
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨B,lag,m,rfl⟩
    rcases s.classify P h n B lag m with i | ⟨φ,hφ,q,_⟩
    · exact (CondensableAlgebraClass.of_eq_of_iff lag.1 (P.cover.connectedEtale h n)).mpr i
    · exact (no ⟨φ,hφ,q⟩).elim
  · rintro rfl
    exact P.cover_mem_extensions h n

/-- Corollary II.12 for the section model, counting isomorphism classes
of Lagrangian algebras, with a criterion for the two-class case. -/
theorem IsSubLagrangian.count (s : P.IsSubLagrangian h n) :
    ((Exts).ncard = 1 ∨ (Exts).ncard = 2) ∧
    ((Exts).ncard = 2 ↔ ∃ ψ, IsSubgroupAlgebraCochain ω P.H ψ ∧ P.CompatibleExtension ψ) := by
  by_cases ex : ∃ ψ, IsSubgroupAlgebraCochain ω P.H ψ ∧ P.CompatibleExtension ψ
  · obtain ⟨ψ,hψ,p⟩ := ex
    have ne : P.F ≠ P.H := mt (P.lagrangian_iff h n).mpr s.nonlagrangian
    have two : (Exts).ncard = 2 := by
      rw [s.extensions_pair P h n hψ p,Set.ncard_pair (P.cover_ne_fullSupport h n ne hψ)]
    exact ⟨Or.inr two,fun _ => ⟨ψ,hψ,p⟩,fun _ => two⟩
  · have one := Set.ncard_eq_one.mpr ⟨_,s.extensions_singleton P h n ex⟩
    exact ⟨Or.inl one,fun two => ((by decide : (1 : ℕ) ≠ 2) (one.symm.trans two)).elim,fun e => (ex e).elim⟩

end CatLib.TwistedEtaleDatum

namespace CatLib.TwistedGradedVec
open CategoryTheory FusionCenter
attribute [local instance] centerRigid FusionCategory.center
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (A : Mon (Center (TwistedGradedVec ω h)))

include n in
/-- Corollary II.12, first assertion. Every sub-Lagrangian algebra
in Z(Vec_G^ω) lies in exactly one or two Lagrangian algebra classes. -/
theorem subLagrangian_one_or_two (s : IsSubLagrangianAlgebra ℂ A) :
    (lagrangianExtensions ℂ A).ncard = 1 ∨ (lagrangianExtensions ℂ A).ncard = 2 := by
  obtain ⟨P,⟨i⟩⟩ := exists_etaleDatum h n A s.etale
  rw [lagrangianExtensions_congr ℂ i]
  exact (TwistedEtaleDatum.IsSubLagrangian.count P h n (s.of_iso i)).1

end CatLib.TwistedGradedVec
