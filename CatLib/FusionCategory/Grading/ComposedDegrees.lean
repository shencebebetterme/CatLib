/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:40:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComposedConstituents
public import CatLib.FusionCategory.Grading.InducedDegrees
public import CatLib.GroupTheory.QuotientTower

/-! # Successive quotients of a fusion grading

For two successive surjective relations the first degree kernel is
contained in the composite kernel. The quotient by the first kernel
identifies the remaining kernel and the induced grading, including the
degrees of individual simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*}
    [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
    (R : TensorRelation k C D) (S : TensorRelation k D E)

theorem degreeKernel_le_comp : γ.degreeKernel R ≤ γ.degreeKernel (R.comp S) := by
  intro g h
  obtain ⟨i,r,rfl⟩ := (γ.mem_degreeKernel R g).mp h
  exact (γ.mem_degreeKernel _ _).mpr ⟨i,⟨_,r,S.unit⟩,rfl⟩

variable [Fintype (SimpleClass D)] [(γ.degreeKernel R).Normal]
    (s : ∀ x, ∃ i, R.occurs i x)
local notation "H" => γ.degreeKernel R
local notation "K" => γ.degreeKernel (R.comp S)
local notation "π" => QuotientGroup.mk' (H)
local notation "δ" => γ.inducedGrading R s

theorem degreeKernel_comp :
    γ.degreeKernel (R.comp S) = ((δ).degreeKernel S).comap (π) := by
  ext g
  rw [mem_degreeKernel,Subgroup.mem_comap,mem_degreeKernel]
  constructor
  · rintro ⟨i,⟨x,r,t⟩,rfl⟩
    exact ⟨x,t,γ.induced_degree R s r⟩
  · rintro ⟨x,t,h⟩
    obtain ⟨i,r,rfl⟩ := (γ.induced_degree_iff R s x g).mp h
    exact ⟨i,⟨x,r,t⟩,rfl⟩

theorem map_degreeKernel_comp :
    (K).map (π) = (δ).degreeKernel S :=
  QuotientGroup.tower_image _ _ _ (γ.degreeKernel_comp R S s)

theorem card_degreeKernel_comp :
    Nat.card (K) = Nat.card (H) * Nat.card ((δ).degreeKernel S) := by
  rw [γ.degreeKernel_comp R S s,Subgroup.card_comap_of_surjective
    _ (QuotientGroup.mk'_surjective _),QuotientGroup.ker_mk']

variable [(γ.degreeKernel (R.comp S)).Normal] [((γ.inducedGrading R s).degreeKernel S).Normal]

/-- The graded form of the third isomorphism theorem. -/
def degreeQuotientEquiv :
    (G ⧸ H) ⧸ (δ).degreeKernel S ≃* G ⧸ K :=
  QuotientGroup.quotientTowerEquiv _ _ _ (γ.degreeKernel_comp R S s)

theorem degreeQuotientEquiv_mk (g : G) :
    γ.degreeQuotientEquiv R S s (QuotientGroup.mk' ((δ).degreeKernel S) ((π) g)) =
      QuotientGroup.mk' (K) g :=
  QuotientGroup.quotientTowerEquiv_mk _ _ _ (γ.degreeKernel_comp R S s) g

theorem induced_degree_comp [Fintype (SimpleClass E)] (t : ∀ z, ∃ x, S.occurs x z)
    (z : SimpleClass E) :
    γ.degreeQuotientEquiv R S s (((δ).inducedGrading S t).degree z) =
      (γ.inducedGrading (R.comp S) (R.surjective_comp S s t)).degree z := by
  obtain ⟨x,u⟩ := t z
  obtain ⟨i,r⟩ := s x
  rw [induced_degree _ S t u,induced_degree γ R s r,degreeQuotientEquiv_mk,
    induced_degree γ (R.comp S) _ (i := i) (x := z) ⟨x,r,u⟩]

end CatLib.FusionGrading
