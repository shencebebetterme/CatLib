/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 09:04:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualGroup
public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Pointed.ProductMultiplication
public import CatLib.FusionCategory.Pointed.BimoduleGenerators

/-! # Multiplication constants for the pointed Morita partner -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum.Admissible
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra Subgroup
open GroupTheoreticalCategory TwoCategory.Pointed Naidu
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {P : SubgroupDatum h}
local notation "T" => TwistedGradedVec ω h
local notation "D" => GroupTheoreticalCategory h P.H P.ψ P.law
local notation "N" => normalizer (P.H : Set G)
variable [IsAlgClosed k] [CharZero k] (s : P.Admissible)
set_option backward.isDefEq.respectTransparency false

theorem smul_carrier {X Y : D} (r : k) (f : X ⟶ Y) :
    (r • f).hom = r • f.hom := by
  let A := P.alg
  let : Simple (RightModules.regular A.X) := simple_regular P.H (Set.toFinite _) P.ψ h P.law
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  let := bimoduleForgetLinear k A (GroupTheoreticalCategory.separable h P.H P.ψ P.law)
    (semisimple_indecomposable h P.H P.ψ P.law).2
  exact (Bimod.forget A (B := A)).map_smul r f

abbrev rep (b : s.dualGroup) : D := s.dualCategorification.productRep b

theorem invertible (b : s.dualGroup) : IsTensorInvertible (s.rep b) :=
  (isTensorInvertible_iff_isUnit _).mpr ((s.degree b).symm ▸ (s.dualGroupEquiv b).isUnit)

def product (b c : s.dualGroup) {d : s.dualGroup} (p : b*c = d) :
    (s.rep b).X ⊗ (s.rep c).X ⟶ (s.rep d).X :=
  Bimodule.tensorProjection (s.rep b) (s.rep c) ≫
    (s.dualCategorification.productBasis b c p).inv.hom

theorem product_assoc (b c d : s.dualGroup) :
    (α_ (s.rep b).X (s.rep c).X (s.rep d).X).hom ≫ (s.rep b).X ◁ s.product c d rfl ≫
        s.product b (c*d) (mul_assoc b c d).symm =
      (s.dualAssociator b c d : k) • (s.product b c rfl ▷ (s.rep d).X ≫ s.product (b*c) d rfl) := by
  unfold product
  exact Bimodule.projection_triple (s.dualCategorification.productBasis b c rfl).inv
    (s.dualCategorification.productBasis c d rfl).inv
    (s.dualCategorification.productBasis (b*c) d rfl).inv
    (s.dualCategorification.productBasis b (c*d) (mul_assoc b c d).symm).inv
    (s.dualAssociator b c d : k)
    ((congrArg Bimod.Hom.hom (s.dualCategorification.productScalar_inv b c d)).trans
      (smul_carrier (P := P) _ _))

variable [P.H.Normal]

def projection : s.dualGroup →* G ⧸ P.H :=
  s.extension.rightHom.comp s.dualGroupEquiv.toMonoidHom

theorem projection_surjective : Function.Surjective s.projection :=
  s.extension.rightHom_surjective.comp s.dualGroupEquiv.surjective

theorem support (b : s.dualGroup) (g : G)
    (e : QuotientGroup.mk' P.H g = s.projection b) : HasDegree (s.rep b) g := by
  let u := s.dualGroupEquiv b
  let x : N := ⟨g,by rw [normalizer_eq_top]; trivial⟩
  have h1 : normalizerHom u = QuotientGroup.mk' (P.H.subgroupOf (N)) x := by
    apply P.normalizerQuotient.injective
    exact e.symm
  have h2 : toSkeleton (s.rep b) = toSkeleton (carrier u) := by
    unfold carrier
    rw [toSkeleton_fromSkeleton_obj]
    exact s.degree b
  obtain ⟨i⟩ := toSkeleton_eq_toSkeleton_iff.mp h2
  exact ((normalizerHom_eq u x).mp h1).of_retract (.ofIso i.symm)

def generators : Generators (QuotientGroup.mk' P.H) s.projection h (fun b => (s.rep b).X)
    s.product := by
  have ex (b : s.dualGroup) (g : G) :
      ∃ v : basis h g ⟶ (s.rep b).X, QuotientGroup.mk' P.H g = s.projection b → v ≠ 0 := by
    by_cases e : QuotientGroup.mk' P.H g = s.projection b
    · obtain ⟨v,hv⟩ := (s.support b g e).line
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun a => (e a).elim⟩
  choose v hv using ex
  refine ⟨v,hv,fun b g c i hb hc => ?_⟩
  have d : QuotientGroup.mk' P.H (g*i) = s.projection (b*c) := by rw [map_mul,hb,hc,map_mul]
  exact product_scalar (s.invertible b) (s.dualCategorification.productBasis b c rfl).symm
    (s.invertible (b*c)) (s.support _ _ d) (hv _ _ hb) (hv _ _ hc) (hv _ _ d)

def fiber : Fiber (QuotientGroup.mk' P.H) s.projection ω s.dualAssociator :=
  s.generators.fiber s.product_assoc

end CatLib.TwistedGradedVec.SubgroupDatum.Admissible
