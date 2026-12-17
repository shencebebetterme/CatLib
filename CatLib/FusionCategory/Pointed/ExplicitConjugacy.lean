/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:32:41 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.TranslationScalars
public import CatLib.FusionCategory.Pointed.GroupTheoreticalModules
public import CatLib.TensorCategory.Module.TransportActions

/-! # Natale's scalar criterion for equivalence of module categories -/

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
local notation "B" => Q.alg

open ModuleInternalHom
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A translated subgroup algebra agrees up to rescaling its basis.
The associator contributes precisely the conjugation cochain. -/
def ScalarMatch (P Q : SubgroupDatum h) (x : G) : Prop :=
  ∃ hx : P.H = Q.H.map (MulAut.conj x).toMonoidHom,
    ∃ s : P.H → kˣ, ∀ a b, P.ψ a b * s (a*b) = s a * s b *
      (conjugationCochain ω x a b * Q.ψ (back hx a) (back hx b))

theorem Matches.scalar {x : G} (w : P.Matches Q x) : P.ScalarMatch Q x := by
  obtain ⟨hx,⟨act⟩⟩ := w
  let F := (rightModuleMonad (B).X).free.obj (homogeneousLine ω h x)
  let M := Bimodule.ofLeftAction (A := Q.alg) P.alg F
  have d (b : Q.H) : Module.finrank k (fiber M (x*b.val)) = 1 :=
    (lineLeftFiber (B).X.obj (show x*b.val = x*b.val from rfl)).finrank_eq.symm.trans
      ((supportedLines_finrank k (Q.H : Set G) (Set.toFinite _) b.val).trans
        (ite_eq_left b.property))
  have dx : Module.finrank k (fiber M x) = 1 := by
    have u := d 1
    rw [Subgroup.coe_one,mul_one] at u
    exact u
  let := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (fiber M x) by simp [dx])
  obtain ⟨v,hv⟩ := exists_ne (0 : fiber M x)
  exact ⟨hx,translation_scalars hx M d hv⟩

variable [IsAlgClosed k] [CharZero k]

/-- Use a cochain for the internal end of the translated free module as a
common reference. Its tautological action supplies the second rescaling. -/
theorem matches_iff_scalar (P Q : SubgroupDatum h) (x : G) :
    P.Matches Q x ↔ P.ScalarMatch Q x := by
  refine ⟨Matches.scalar,?_⟩
  rintro ⟨hx,s,hs⟩
  obtain ⟨i,f,e,φ,hφ,he,test⟩ := P.translated_cochain Q x hx
  let D : SubgroupDatum h := ⟨P.H,φ,hφ⟩
  have w : D.Matches Q x := by
    let a : D.alg ≅ endAlgebra e := eqToIso he.symm
    let := MixedGram.homActionEquiv D.alg e a.hom
    let : IsMonHom (Iso.refl D.alg.X).hom := inferInstanceAs (IsMonHom (𝟙 D.alg.X))
    exact ⟨hx,⟨ModObj.ofIso (Iso.refl D.alg.X) f⟩⟩
  obtain ⟨_,r,hr⟩ := w.scalar
  refine test.mpr ⟨fun a => s a / r a,fun a b => ?_⟩
  rw [← mul_div_assoc,hs,div_mul_div_comm,div_mul_eq_mul_div,div_eq_div_iff_mul_eq_mul]
  have eq := hr a b
  change φ a b * r (a*b) = r a * r b *
    (conjugationCochain ω x a b * Q.ψ (back hx a) (back hx b)) at eq
  rw [mul_assoc (s a * s b) (φ a b),eq]
  ac_rfl

/-- Natale, Theorem 1.1, using the associator rather than its inverse as ω. -/
theorem equivalent_iff_scalar (P Q : SubgroupDatum h) :
    Nonempty (ModuleEquivalence T (RightModules P.alg.X) (RightModules Q.alg.X)) ↔
      ∃ x, P.ScalarMatch Q x := by
  rw [equivalent_iff,Conjugate]
  exact exists_congr (matches_iff_scalar P Q)

theorem moduleParameters_eq_iff (D P Q : SubgroupDatum h) :
    GroupTheoreticalCategory.moduleParameters h D.H D.ψ D.law (Quotient.mk _ P) =
    GroupTheoreticalCategory.moduleParameters h D.H D.ψ D.law (Quotient.mk _ Q) ↔
      ∃ x, P.ScalarMatch Q x := by
  rw [Equiv.apply_eq_iff_eq,Quotient.eq,← equivalent_iff_scalar]
  exact (equivalent_iff P Q).symm

end CatLib.TwistedGradedVec.SubgroupDatum
