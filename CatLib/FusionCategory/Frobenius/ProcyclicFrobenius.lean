/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:42:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BoundedNormalizer

/-! # The continuous Frobenius operator

A determinant-one intertwiner for an automorphism of a compact
irreducible geometric group has bounded integral powers. These powers
therefore extend from the integers to the profinite integers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Multiplicative

abbrev ProInt := completion (Multiplicative ℤ)

def frobenius : ProInt := incl _ (ofAdd (1 : ℤ))

theorem frobenius_zpow (k : Multiplicative ℤ) : frobenius ^ k.toAdd = incl _ k := by
  rw [frobenius,← map_zpow,← ofAdd_zsmul,smul_eq_mul,mul_one]
  rfl

theorem proInt_induction {C : ProInt → Prop} (closed : IsClosed {z | C z})
    (one : C 1) (mul : ∀ z w, C z → C w → C (z*w)) (inv : ∀ z, C z → C z⁻¹)
    (gen : C frobenius) (z : ProInt) : C z := by
  let H : Subgroup ProInt := ⟨⟨⟨{z | C z}, fun {x y} => mul x y⟩,one⟩,fun {x} => inv x⟩
  apply closure_minimal (s := Set.range (incl (Multiplicative ℤ))) _ closed (incl_dense _ z)
  rintro _ ⟨k,rfl⟩
  rw [← frobenius_zpow]
  exact H.zpow_mem gen _

variable {P V : Type} [Group P] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ P V} {p : ℕ} [Fact p.Prime] {κ : ℂ ≃+* PadicAlgCl p}

omit [FiniteDimensional ℂ V] in
theorem normal_powers {u : (End ℂ V)ˣ} {φ : P ≃* P}
    (h : ∀ a, u.val * σ a = σ (φ a) * u.val) (n : ℤ) (a : P) :
    ∃ b, (u^n).val * σ a = σ b * (u^n).val := by
  let t := σ.toHomUnits
  have e (g : P) : u * t g = t (φ g) * u := Units.ext (h g)
  have norm : u ∈ Subgroup.normalizer (t.range : Set (End ℂ V)ˣ) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨φ g,by rw [e,mul_inv_cancel_right]⟩
    rintro ⟨g,hg⟩
    obtain ⟨b,rfl⟩ := φ.surjective g
    refine ⟨b,mul_left_cancel (a := u) ?_⟩
    rw [e,hg,inv_mul_cancel_right]
  have pow := (Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer _).zpow_mem norm n) (t a)).mp (show t a ∈ t.range from ⟨a,rfl⟩)
  obtain ⟨b,hb⟩ := pow
  have eq : u^n * t a = t b * u^n := by rw [hb,inv_mul_cancel_right]
  exact ⟨b,congrArg Units.val eq⟩

variable [TopologicalSpace P] [CompactSpace P]

structure FrobeniusOperator (σ : Representation ℂ P V) (κ : ℂ →+* PadicAlgCl p)
    (φ : P ≃ₜ* P) (T : Representation ℂ ProInt V) : Prop where
  cont : PlaceContinuous κ T
  det : ∀ z, LinearMap.det (T z) = 1
  intertwines : ∀ a, T frobenius * σ a = σ (φ a) * T frobenius

theorem operator_of_continuous (ir : σ.IsIrreducible) (c : PlaceContinuous κ.toRingHom σ)
    (φ : P ≃ₜ* P)
    (u : (End ℂ V)ˣ) (det : LinearMap.det u.val = 1)
    (inter : ∀ a, u.val * σ a = σ (φ a) * u.val) :
    ∃ T, FrobeniusOperator σ κ.toRingHom φ T := by
  let z := zpowersHom _ u
  let t : Representation ℂ (Multiplicative ℤ) V := (Units.coeHom _).comp z
  have hd (k : Multiplicative ℤ) : LinearMap.det (t k) = 1 := by
    have d : Units.map (LinearMap.det (M := V) (A := ℂ)) u = 1 := Units.ext det
    have e := map_zpow (Units.map (LinearMap.det (M := V) (A := ℂ))) u k.toAdd
    rw [d,one_zpow] at e
    exact congrArg Units.val e
  have hb : PlaceBounded κ.toRingHom t := bounded_normalizer ir c.bounded z
    (fun k => normal_powers (φ := φ.toMulEquiv) inter k.toAdd) hd
  obtain ⟨T,c,e⟩ := extend_bounded κ t hb
  have res (k) : T (incl _ k) = t k := DFunLike.congr_fun e k
  have cf : PlaceContinuous κ.toRingHom T := c
  refine ⟨T,cf,fun w => ?_,fun a => ?_⟩
  · apply κ.injective
    exact congrFun ((incl_dense _).equalizer cf.det (continuous_const (y := κ 1))
      (funext fun k => by dsimp only [Function.comp_apply]; rw [res,hd]; rfl)) w
  have hu : T frobenius = u.val := by
    rw [frobenius,res]
    change (u ^ (1 : ℤ)).val = _
    rw [zpow_one]
  rw [hu]
  exact inter a

theorem operator_of_intertwiner (h : Geometric κ.toRingHom σ) (φ : P ≃ₜ* P)
    (u : (End ℂ V)ˣ) (det : LinearMap.det u.val = 1)
    (inter : ∀ a, u.val * σ a = σ (φ a) * u.val) :
    ∃ T, FrobeniusOperator σ κ.toRingHom φ T :=
  operator_of_continuous h.irr h.cont φ u det inter

theorem exists_operator {G : Type} [Group G] [Group.FG G] {S : Set G} {r : ℕ}
    (hr : 0 < r) (φ : geometric S r ≃ₜ* geometric S r)
    {τ : Representation ℂ (geometric S r) V} (h : Geometric κ.toRingHom τ) :
    ∃ T, FrobeniusOperator τ κ.toRingHom (frobeniusPower φ (period V S r)) T := by
  obtain ⟨u,d,e⟩ := frobenius_intertwiner hr φ h
  exact operator_of_intertwiner h _ u d e

end CatLib.Frobenius.External.Companion
