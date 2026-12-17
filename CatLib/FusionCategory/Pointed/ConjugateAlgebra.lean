/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:33:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.ExplicitConjugacy
public import CatLib.FusionCategory.Pointed.DualExtension

/-! # Conjugate subgroup algebras and pointed duals -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory Limits GradedVec GradedVec.SubgroupAlgebra
open scoped Classical MonObj
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P Q : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "A" => P.alg
local notation "B" => Q.alg

/-- The algebra on the conjugate subgroup with its multiplication transported
by the tensorator of conjugation. -/
def translated (Q : SubgroupDatum h) (x : G) : SubgroupDatum h :=
  ⟨Q.H.comap (rightConjugation x).toMonoidHom,_,conjugationCochain_subgroup h x Q.H Q.ψ Q.law⟩

omit [Finite G] in
theorem translated_group (Q : SubgroupDatum h) (x : G) :
    (Q.translated x).H = Q.H.map (MulAut.conj x).toMonoidHom := by
  rw [Subgroup.map_equiv_eq_comap_symm']
  change Q.H.comap (MulAut.conj x⁻¹).toMonoidHom = _
  rw [map_inv]
  rfl

theorem subgroup_of_iso (i : P.alg ≅ Q.alg) : P.H = Q.H := by
  let t := (GradedVec.IsFinite k G).ι.mapIso ((Mon.forget T).mapIso i)
  ext a
  have z := (supportedLines_finrank k (P.H : Set G) (Set.toFinite _) a).symm.trans
    ((t.app ⟨a⟩).toLinearEquiv.finrank_eq.trans
      (supportedLines_finrank k (Q.H : Set G) (Set.toFinite _) a))
  by_cases ha : a ∈ P.H <;> by_cases hb : a ∈ Q.H <;> simp_all

private theorem with_support (P Q : SubgroupDatum h) (x : G) (e : P.H = (Q.translated x).H) :
    P.ScalarMatch Q x ↔ Nonempty (P.alg ≅ (Q.translated x).alg) := by
  obtain ⟨H,ψ,hψ⟩ := P
  change H = _ at e
  subst H
  rw [iso_iff_rescaling _ _ h ψ (Q.translated x).ψ hψ (Q.translated x).law]
  exact ⟨fun ⟨_,s,hs⟩ => ⟨s,hs⟩,fun ⟨s,hs⟩ => ⟨translated_group Q x,s,hs⟩⟩

theorem scalar_iff_iso (P Q : SubgroupDatum h) (x : G) :
    P.ScalarMatch Q x ↔ Nonempty (P.alg ≅ (Q.translated x).alg) :=
  ⟨fun w => (with_support P Q x (w.choose.trans (translated_group Q x).symm)).mp w,
    fun w => (with_support P Q x (subgroup_of_iso w.some)).mpr w⟩

variable [IsAlgClosed k] [CharZero k]

/-- Natale, Theorem 1.2, in the explicit conjugate algebra model. -/
theorem equivalent_iff_conjugate_algebra (P Q : SubgroupDatum h) :
    Nonempty (ModuleEquivalence T (RightModules P.alg.X) (RightModules Q.alg.X)) ↔
      ∃ x, Nonempty (P.alg ≅ (Q.translated x).alg) := by
  rw [equivalent_iff_scalar]
  exact exists_congr (scalar_iff_iso P Q)

/-- Naidu's test with the obstruction expressed entirely in group cochains. -/
theorem pointed_dual_iff_scalar (P : SubgroupDatum h) :
    IsPointedTensorCategory (C := GroupTheoreticalCategory h P.H P.ψ P.law) ↔
      IsMulCommutative P.H ∧ P.H.Normal ∧ ∀ x, P.ScalarMatch P x := by
  rw [pointed_dual_iff]
  exact ⟨fun s => ⟨s.abelian,s.normal,fun x => (s.invariant x).scalar⟩,
    fun ⟨a,n,t⟩ => ⟨a,n,fun x => (matches_iff_scalar P P x).mpr (t x)⟩⟩

end CatLib.TwistedGradedVec.SubgroupDatum
