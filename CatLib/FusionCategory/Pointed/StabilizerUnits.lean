/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:00:56 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerLabels

/-! # The scalar coordinates on the actual group of invertible classes -/

@[expose] public section
noncomputable section
namespace CatLib.GelakiNaidu
open CategoryTheory MonoidalCategory Limits GradedVec
open GroupTheoreticalCategory TwistedGradedVec TwistedGradedVec.SubgroupDatum
open Subgroup
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
    {hω : IsAssociatorCocycle ω} {P : SubgroupDatum hω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "D" => Bimod P.alg P.alg
local notation "N" => normalizer (P.H : Set G)
local notation "Ω" => (fun a b c => (ω a b c)⁻¹)
open GroupIndicator
variable {M Q : Bimod P.alg P.alg} {x y : normalizer (P.H : Set G)}
    (n : IsNormalizedAssociator ω) (u : P.ψ 1 1 = 1)
variable {ρ τ : P.H → kˣ}
local notation "U" => (Skeleton (Bimod P.alg P.alg))ˣ
local notation "π" => QuotientGroup.mk' (P.H.subgroupOf (normalizer P.H))
local notation "F" => normalizerHom (hω := hω) (hψ := P.law)

theorem map_left (f : M ⟶ Q) {a b : G} (h : P.H) (p : h.val*a = b) (v : fiber M a) :
    f.hom.hom.app ⟨b⟩ (left M h p v) = left Q h p (f.hom.hom.app ⟨a⟩ v) := by
  have e := congrArg (fun m : P.alg.X ⊗ M.X ⟶ Q.X =>
    m.hom.app ⟨b⟩ (pureTensor P.alg.X.obj M.X.obj p (P.basis h) v)) f.left_act_hom
  exact e.trans (congrArg (Q.actLeft.hom.app ⟨b⟩)
    (whiskerLeft_pureTensor P.alg.X.obj M.X.obj p f.hom.hom (P.basis h) v))

theorem map_right (f : M ⟶ Q) {a b : G} (h : P.H) (p : a*h.val = b) (v : fiber M a) :
    f.hom.hom.app ⟨b⟩ (right M h p v) = right Q h p (f.hom.hom.app ⟨a⟩ v) := by
  have e := congrArg (fun m : M.X ⊗ P.alg.X ⟶ Q.X =>
    m.hom.app ⟨b⟩ (pureTensor M.X.obj P.alg.X.obj p v (P.basis h))) f.right_act_hom
  exact e.trans (congrArg (Q.actRight.hom.app ⟨b⟩)
    (whiskerRight_pureTensor M.X.obj P.alg.X.obj p f.hom.hom v (P.basis h)))

theorem ActsBy.iso (a : ActsBy M x ρ) (i : M ≅ Q) : ActsBy Q x ρ := by
  intro h v
  let w := i.inv.hom.hom.app ⟨x.val⟩ v
  have id : i.hom.hom.hom.app ⟨x.val⟩ w = v :=
    congrArg (fun f : Q ⟶ Q => f.hom.hom.app ⟨x.val⟩ v) i.inv_hom_id
  let s := atNormalizer x h
  have z := congrArg (i.hom.hom.hom.app ⟨x.val⟩) (a h w)
  change i.hom.hom.hom.app ⟨x.val⟩ (right M (back x.val s) (back_slide x.val s)
    (left M h rfl w)) = i.hom.hom.hom.app ⟨x.val⟩ ((ρ h : k) • w) at z
  rw [map_right,map_left,map_smul,id] at z
  exact z

variable [IsAlgClosed k] [CharZero k]
include n u

theorem realize_unit (e : Trivializes Ω P.ψ x ρ) :
    ∃! b : U, (F) b = π x ∧ ActsBy (carrier b) x ρ := by
  obtain ⟨i,⟨iv,hx,d⟩,uniq⟩ := realize_scalar n u e
  obtain ⟨b,hb⟩ := (isTensorInvertible_iff_isUnit _).mp iv
  obtain ⟨t⟩ : Nonempty (carrier b ≅ i.rep) :=
    toSkeleton_eq_toSkeleton_iff.mp ((toSkeleton_fromSkeleton_obj b.val).trans hb)
  refine ⟨b,⟨(normalizerHom_eq b x).mpr (hx.of_retract (.ofIso t.symm)),d.iso t.symm⟩,?_⟩
  rintro c ⟨q,r⟩
  let := FusionCategory.simpleUnit (C := D) k
  let := (carrier_invertible c).simple
  let j := SimpleClass.of (carrier c)
  let l := SimpleClass.repOfIso (carrier c)
  have h := (normalizerHom_eq c x).mp q
  have w : j = i := uniq j ⟨(isTensorInvertible_iff_isUnit _).mpr
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨l⟩).symm ▸
      (isTensorInvertible_iff_isUnit _).mp (carrier_invertible c)),
    h.of_retract (.ofIso l.symm),r.iso l.symm⟩
  apply Units.ext
  exact (toSkeleton_fromSkeleton_obj c.val).symm.trans
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨l.symm ≪≫ eqToIso (congrArg SimpleClass.rep w)⟩).trans hb.symm)

theorem in_range_iff (x : N) : π x ∈ (F).range ↔ ∃ ρ, Trivializes Ω P.ψ x ρ := by
  constructor
  · rintro ⟨b,hb⟩
    have d := (normalizerHom_eq b x).mp hb
    obtain ⟨σ,a,_⟩ := exists_scalar (carrier_invertible b) d
    exact ⟨σ,a.trivializes d⟩
  · rintro ⟨σ,e⟩
    obtain ⟨b,⟨hb,_⟩,_⟩ := realize_unit n u e
    exact ⟨b,hb⟩

theorem unit_product {b c : U} (hx : (F) b = π x) (hy : (F) c = π y)
    (l : ActsBy (carrier b) x ρ) (m : ActsBy (carrier c) y τ) (a : P.H) :
    ActsBy (carrier (b*c)) (x*y*lift a)
      (fun h => correctedBeta Ω P.ψ x y a h * ρ h * τ (conj x h)) := by
  have eq : toSkeleton (carrier b ⊗ carrier c) = toSkeleton (carrier (b*c)) := by
    unfold carrier
    rw [Skeleton.toSkeleton_tensorObj,toSkeleton_fromSkeleton_obj,
      toSkeleton_fromSkeleton_obj,toSkeleton_fromSkeleton_obj]
    rfl
  exact (ActsBy.product n u (carrier_invertible b) (carrier_invertible c)
    ((normalizerHom_eq b x).mp hx) ((normalizerHom_eq c y).mp hy) l m a).iso
    (toSkeleton_eq_toSkeleton_iff.mp eq).some

end CatLib.GelakiNaidu
