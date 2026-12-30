/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:38:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeometricMonodromy

/-! # A common Frobenius period

The bound is the factorial of the size of the discrete character set.
In particular it works uniformly in the auxiliary prime, coefficient
identification and continuous automorphism. No action on the discrete
group is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set

variable {G V P : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [Group P] [TopologicalSpace P] {L : Type} [NormedField L]

variable (V) in
def geometricCharacters (κ : ℂ →+* L) (P : Type) [Group P] [TopologicalSpace P] :
    Set (P → ℂ) :=
  {χ | ∃ σ : Representation ℂ P V, Geometric κ σ ∧ character σ = χ}

variable (V) in
def period (S : Set G) (r : ℕ) : ℕ := (Nat.card (family V S r)).factorial

theorem period_pos (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set G) (r : ℕ) :
    0 < period V S r := Nat.factorial_pos _

def frobeniusPower (φ : P ≃ₜ* P) : ℕ → (P ≃ₜ* P)
  | 0 => .refl P
  | m+1 => φ.trans (frobeniusPower φ m)

theorem frobeniusPower_apply (φ : P ≃ₜ* P) (m : ℕ) (a : P) :
    frobeniusPower φ m a = φ^[m] a := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact ih (φ a)

variable (V) in
def onCharacters (κ : ℂ →+* L) (φ : P ≃ₜ* P) :
    Equiv.Perm (geometricCharacters V κ P) where
  toFun χ := ⟨χ.val ∘ φ,by
    obtain ⟨σ,h,e⟩ := χ.prop
    exact ⟨_,h.precomp φ,congrArg (fun f => f ∘ φ) e⟩⟩
  invFun χ := ⟨χ.val ∘ φ.symm,by
    obtain ⟨σ,h,e⟩ := χ.prop
    exact ⟨_,h.precomp φ.symm,congrArg (fun f => f ∘ φ.symm) e⟩⟩
  left_inv _ := Subtype.ext (funext fun x => by simp)
  right_inv _ := Subtype.ext (funext fun x => by simp)

theorem onCharacters_pow {κ : ℂ →+* L} (φ : P ≃ₜ* P)
    (χ : geometricCharacters V κ P) (m : ℕ) (a : P) :
    ((onCharacters V κ φ ^ m) χ).val a = χ.val (frobeniusPower φ m a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih (φ a)

variable [Group.FG G] [FiniteDimensional ℂ V] {S : Set G} {r : ℕ}
    {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* PadicAlgCl p}

omit [Group.FG G] [FiniteDimensional ℂ V] in
theorem geometric_ext {κ : ℂ →+* L} {s : G →* P} (d : DenseRange s)
    {χ ψ : geometricCharacters V κ P} (e : χ.val ∘ s = ψ.val ∘ s) : χ = ψ := by
  obtain ⟨_,σ,h,rfl⟩ := χ
  obtain ⟨_,τ,k,rfl⟩ := ψ
  apply Subtype.ext
  apply funext
  intro a
  apply κ.injective
  exact congrFun (d.equalizer (h.cont (LinearMap.trace ℂ V))
    (k.cont (LinearMap.trace ℂ V)) (funext fun g => congrArg κ (congrFun e g))) a

variable (V ι S) in
def restrictCharacter (hr : 0 < r) :
    geometricCharacters V ι.toRingHom (geometric S r) ↪ family V S r where
  toFun χ := ⟨χ.val ∘ project S r,by
    obtain ⟨σ,h,e⟩ := χ.prop
    exact ⟨_,h.admissible hr,congrArg (fun f => f ∘ project S r) e⟩⟩
  inj' _ _ e := geometric_ext (project_dense S r) (congrArg Subtype.val e)

/-- It suffices for the translates of the given character to restrict
to the finite family. This version also applies on a specialized group. -/
theorem fixed_of_translates {κ : ℂ →+* L} {s : G →* P} (d : DenseRange s)
    (hr : 0 < r) (φ : P ≃ₜ* P) {σ : Representation ℂ P V} (h : Geometric κ σ)
    (ad : ∀ ψ : P ≃ₜ* P, Admissible S r (pull (pull σ ψ.toMulEquiv.toMonoidHom) s))
    (a : P) : character σ (frobeniusPower φ (period V S r) a) = character σ a := by
  let t (χ : geometricCharacters V κ P) := ∀ ψ : P ≃ₜ* P, χ.val ∘ ψ ∘ s ∈ family V S r
  let f := onCharacters V κ φ
  have stable (χ) : t (f χ) ↔ t χ := by
    constructor
    · intro g ψ
      have he := g (ψ.trans φ.symm)
      change (χ.val ∘ φ) ∘ (ψ.trans φ.symm) ∘ s ∈ family V S r at he
      simpa [Function.comp_def] using he
    exact fun g ψ => g (ψ.trans φ)
  let T := {χ // t χ}
  let χ : T := ⟨⟨_,σ,h,rfl⟩,fun ψ => ⟨_,ad ψ,rfl⟩⟩
  let e : T ↪ family V S r := {
    toFun y := ⟨y.val.val ∘ s,y.prop (.refl P)⟩
    inj' := fun _ _ eq => Subtype.ext (geometric_ext d (congrArg Subtype.val eq)) }
  have := (family_finite V S hr).to_subtype
  have : Finite T := Finite.of_injective e e.injective
  have dv : Nat.card (Equiv.Perm T) ∣ period V S r := by
    rw [Nat.card_perm]
    exact Nat.factorial_dvd_factorial (Nat.card_le_card_of_injective e e.injective)
  have one : f.subtypePerm stable ^ period V S r = 1 := by
    obtain ⟨k,hk⟩ := dv
    rw [hk,pow_mul,pow_card_eq_one',one_pow]
  rw [Equiv.Perm.subtypePerm_pow] at one
  have ev : (f ^ period V S r) χ.val = χ.val := congrArg (fun z : Equiv.Perm T => (z χ).val) one
  exact (onCharacters_pow φ χ.val (period V S r) a).symm.trans
    (congrArg (fun x => x.val a) ev)

theorem fixed_character (hr : 0 < r) (φ : geometric S r ≃ₜ* geometric S r)
    {σ : Representation ℂ (geometric S r) V} (h : Geometric ι.toRingHom σ)
    (a : geometric S r) :
    character σ (frobeniusPower φ (period V S r) a) = character σ a :=
  fixed_of_translates (project_dense S r) hr φ h (fun ψ => (h.precomp ψ).admissible hr) a

omit [Group.FG G] [TopologicalSpace P] in
theorem special_intertwiner (σ τ : Representation ℂ P V) (irr : σ.IsIrreducible)
    (tr : ∀ a, character σ a = character τ a) :
    ∃ u : (End ℂ V)ˣ, LinearMap.det u.val = 1 ∧ ∀ a, u.val * σ a = τ a * u.val := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ P) σ.asModule
  obtain ⟨e,he⟩ := conjugate_of_trace σ τ irr tr
  have ne : LinearMap.det e.toLinearMap ≠ 0 :=
    (LinearEquiv.coe_det e) ▸ (LinearEquiv.det e).ne_zero
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det e.toLinearMap)⁻¹
    (Module.finrank_pos (R := ℂ) (M := V))
  have hd : LinearMap.det (z • e.toLinearMap) = 1 := by
    rw [LinearMap.det_smul,hz,inv_mul_cancel₀ ne]
  obtain ⟨u,hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (hd.symm ▸ isUnit_one)
  refine ⟨u,hu.symm ▸ hd,fun a => ?_⟩
  rw [hu,← he]
  exact LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]

theorem frobenius_intertwiner (hr : 0 < r) (φ : geometric S r ≃ₜ* geometric S r)
    {σ : Representation ℂ (geometric S r) V} (h : Geometric ι.toRingHom σ) :
    ∃ u : (End ℂ V)ˣ, LinearMap.det u.val = 1 ∧ ∀ a,
      u.val * σ a = σ (frobeniusPower φ (period V S r) a) * u.val :=
  special_intertwiner σ (pull σ (frobeniusPower φ (period V S r)).toMulEquiv.toMonoidHom)
    h.irr (fun a => (fixed_character hr φ h a).symm)

end CatLib.Frobenius.External.Companion
