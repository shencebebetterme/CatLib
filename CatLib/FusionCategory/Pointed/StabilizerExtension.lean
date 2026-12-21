/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:01:55 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.StabilizerUnits
public import Mathlib.Algebra.Group.TransferInstance

/-! # The corrected Gelaki–Naidu crossed product -/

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
variable [IsAlgClosed k] [CharZero k]
local notation "K" => MonoidHom.range (F)
local notation "X" => MonoidHom.range (F) × (P.H →* kˣ)

omit [Finite G] [IsAlgClosed k] [CharZero k] in
theorem trivializes_mul (e : Trivializes Ω P.ψ x ρ) (χ : P.H →* kˣ) :
    Trivializes Ω P.ψ x (fun h => ρ h * χ h) := by
  intro h t
  dsimp only
  rw [← e,map_mul,mul_mul_mul_comm,mul_div_mul_right_eq_div]

omit [Finite G] [IsAlgClosed k] [CharZero k] in
theorem trivializes_ratio (e : Trivializes Ω P.ψ x ρ) (d : Trivializes Ω P.ψ x τ) :
    ∃ χ : P.H →* kˣ, (fun h => ρ h * χ h) = τ := by
  refine ⟨MonoidHom.mk' (fun h => τ h / ρ h) ?_,?_⟩
  · intro h t
    have w := (e h t).trans (d h t).symm
    rw [div_mul_div_comm,div_eq_div_iff_mul_eq_mul]
    exact (mul_comm _ _).trans (div_eq_div_iff_mul_eq_mul.mp w)
  · funext h
    change ρ h * (τ h / ρ h) = τ h
    rw [mul_div_cancel]

include n u

/-- Coordinates exist for every section of the normalizer quotient. -/
theorem exists_coordinates :
    ∃ (σ : K → N) (η : K → P.H → kˣ) (a : K → K → P.H),
      (∀ g, π (σ g) = g.val) ∧ (∀ g, Trivializes Ω P.ψ (σ g) (η g)) ∧
      ∀ g h, σ g * σ h * lift (a g h) = σ (g*h) := by
  choose σ hs using fun g : K => QuotientGroup.mk'_surjective (P.H.subgroupOf (normalizer P.H)) g.val
  choose η he using fun g : K => (in_range_iff n u (σ g)).mp (by rw [hs];exact g.property)
  have j (g h : K) : ∃ a : P.H, σ g * σ h * lift a = σ (g*h) := by
    have t : π (σ g * σ h) = π (σ (g*h)) := by rw [map_mul,hs,hs,hs];rfl
    have m := QuotientGroup.eq.mp t
    exact ⟨⟨_,m⟩,mul_inv_cancel_left _ _⟩
  choose a ha using j
  exact ⟨σ,η,a,hs,he,ha⟩

/-- The character over g twists the chosen scalar representation η_g.
The bijection takes values in the units of the skeleton. -/
theorem scalar_bijection (σ : K → N) (η : K → P.H → kˣ)
    (hs : ∀ g, π (σ g) = g.val) (he : ∀ g, Trivializes Ω P.ψ (σ g) (η g)) :
    ∃ e : X ≃ U, ∀ p, (F) (e p) = p.1.val ∧
      ActsBy (carrier (e p)) (σ p.1) (fun h => η p.1 h * p.2 h) := by
  choose b hb uniq using fun p : X =>
    show ∃ b : U, ((F) b = π (σ p.1) ∧ ActsBy (carrier b) (σ p.1)
      (fun h => η p.1 h * p.2 h)) ∧
      ∀ c : U, (F) c = π (σ p.1) ∧ ActsBy (carrier c) (σ p.1)
        (fun h => η p.1 h * p.2 h) → c = b from
    realize_unit n u (trivializes_mul (he p.1) p.2)
  have proj (p : X) : (F) (b p) = p.1.val := (hb p).1.trans (hs p.1)
  have bi : Function.Bijective b := by
    constructor
    · rintro ⟨g,χ⟩ ⟨g',χ'⟩ w
      have eq : g = g' := Subtype.ext ((proj (g,χ)).symm.trans
        ((congrArg (F) w).trans (proj (g',χ'))))
      subst g'
      have d := (normalizerHom_eq _ _).mp (hb (g,χ)).1
      have l := (hb (g,χ')).2
      rw [← w] at l
      have z := (exists_scalar (carrier_invertible _) d).unique (hb (g,χ)).2 l
      have t : χ = χ' := MonoidHom.ext fun h => mul_left_cancel (congrFun z h)
      rw [t]
    · intro c
      let g : K := ⟨(F) c,c,rfl⟩
      have v : (F) c = π (σ g) := (hs g).symm
      have d := (normalizerHom_eq c _).mp v
      obtain ⟨τ,r,_⟩ := exists_scalar (carrier_invertible c) d
      obtain ⟨χ,t⟩ := trivializes_ratio (he g) (r.trivializes d)
      exact ⟨(g,χ),(uniq (g,χ) c ⟨v,t.symm ▸ r⟩).symm⟩
  exact ⟨Equiv.ofBijective b bi, fun p => ⟨proj p,(hb p).2⟩⟩


/-- Theorem 5.2 with the corrected coefficient. For arbitrary
representatives and trivializations, multiplication is the formula
after (7) on K × Ĥ. The equivalence records both scalar coordinates. -/
theorem crossed_product (σ : K → N) (η : K → P.H → kˣ) (a : K → K → P.H)
    (hs : ∀ g, π (σ g) = g.val) (he : ∀ g, Trivializes Ω P.ψ (σ g) (η g))
    (ha : ∀ g h, σ g * σ h * lift (a g h) = σ (g*h)) :
    ∃ B : Group X, letI : Mul X := B.toMul
    ∃ e : X ≃* U,
      (∀ p, (F) (e p) = p.1.val ∧ ActsBy (carrier (e p)) (σ p.1) (fun h => η p.1 h * p.2 h)) ∧
      ∀ p q : X, (p*q).1 = p.1*q.1 ∧ ∀ h : P.H,
        (p*q).2 h =
          factor (σ p.1) (correctedBeta Ω P.ψ (σ p.1) (σ q.1) (a p.1 q.1))
            (η p.1) (η q.1) (η (p.1*q.1)) h * p.2 h * q.2 (conj (σ p.1) h) := by
  obtain ⟨e,d⟩ := scalar_bijection n u σ η hs he
  let := e.group
  let : Mul X := e.mul
  let j : X ≃* U := e.mulEquiv
  refine ⟨e.group,j,d,?_⟩
  intro p q
  have b (t : X) : (F) (j t) = π (σ t.1) := (d t).1.trans (hs _).symm
  have l : (p*q).1 = p.1*q.1 := by
    apply Subtype.ext
    exact (d (p*q)).1.symm.trans ((congrArg (F) (map_mul j p q)).trans
      ((map_mul (F) (j p) (j q)).trans (congrArg₂ (· * ·) (d p).1 (d q).1)))
  refine ⟨l,fun h => ?_⟩
  have z := unit_product n u (b p) (b q) (d p).2 (d q).2 (a p.1 q.1)
  rw [← map_mul,ha,← l] at z
  have w := (exists_scalar (carrier_invertible (j (p*q))) ((normalizerHom_eq _ _).mp (b (p*q)))).unique
    (d (p*q)).2 z
  have v := congrFun w h
  rw [l] at v
  apply mul_left_cancel (a := η (p.1*q.1) h)
  rw [v]
  apply Additive.ofMul.injective
  simp only [factor,ofMul_mul,ofMul_div]
  abel

end CatLib.GelakiNaidu
