/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:54 +08:00
-/
module

public import CatLib.FusionRing.ActionSpan

/-! # Equal character and an irreducible action

Over an algebraically closed field of characteristic zero, two
finite-dimensional representations of a unital ring with the same
character are conjugate as soon as one is irreducible. The ring need
not be semisimple. The argument first compares their trace pairings,
then extracts an intertwiner by evaluating the correspondence on a
column of rank-one operators.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type*} [Ring A] {L : Type*} [Field L]
    {V W : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    (ρ : A →+* End L V) (σ : A →+* End L W)

/-- Pair an operator against every action matrix. -/
def tracePairing : End L V →ₗ[L] (A → L) :=
  LinearMap.pi fun a => (LinearMap.trace L V).comp (LinearMap.mulRight L (ρ a))

omit [FiniteDimensional L V] in
@[simp] lemma tracePairing_apply (x : End L V) (a : A) :
    tracePairing ρ x a = LinearMap.trace L V (x * ρ a) := rfl

variable [Nontrivial V] [IsAlgClosed L]
    (irr : ∀ U : Submodule L V, (∀ a : A, ∀ v ∈ U, ρ a v ∈ U) → U = ⊥ ∨ U = ⊤)
    (ht : ∀ a, LinearMap.trace L V (ρ a) = LinearMap.trace L W (σ a))

include irr in
theorem tracePairing_injective : Function.Injective (tracePairing ρ) :=
  fun _ _ e => trace_separates ρ irr (congrFun e)

omit [FiniteDimensional L W] in
include irr ht in
theorem tracePairing_range_le :
    LinearMap.range (tracePairing ρ) ≤ LinearMap.range (tracePairing σ) := by
  rintro _ ⟨x,rfl⟩
  have hx := dense ρ irr (show x ∈ (⊤ : Submodule L (End L V)) from trivial)
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨σ a, funext fun b => by simp only [tracePairing_apply, ← map_mul, ht]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [map_smul]; exact Submodule.smul_mem _ c i

variable [CharZero L]

omit [Nontrivial V] [IsAlgClosed L] in
include ht in
theorem finrank_eq_of_trace : finrank L V = finrank L W := by
  have h := ht 1
  rw [map_one ρ, map_one σ, LinearMap.trace_one, LinearMap.trace_one] at h
  exact Nat.cast_injective (R := L) h

include irr ht

/-- Matching the traces on the ring gives a correspondence on the
whole endomorphism spaces compatible with multiplication on the left. -/
theorem matching_operators :
    ∃ e : End L V ≃ₗ[L] End L W, ∀ a x, e (ρ a * x) = σ a * e x := by
  obtain ⟨p,hp⟩ := (tracePairing ρ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (tracePairing_injective ρ irr))
  let t := p.comp (tracePairing σ)
  have lift (x : End L V) : ∃ y, tracePairing σ y = tracePairing ρ x :=
    tracePairing_range_le ρ σ irr ht ⟨x,rfl⟩
  have surj : Function.Surjective t := by
    intro x
    obtain ⟨y,h⟩ := lift x
    exact ⟨y,(congrArg p h).trans (LinearMap.congr_fun hp x)⟩
  have dim : finrank L (End L W) = finrank L (End L V) := by
    rw [finrank_linearMap,finrank_linearMap,finrank_eq_of_trace ρ σ ht]
  have inj : Function.Injective t :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj
  let e := (LinearEquiv.ofBijective t ⟨inj,surj⟩).symm
  have eq (x : End L V) : tracePairing σ (e x) = tracePairing ρ x := by
    obtain ⟨y,h⟩ := lift x
    have ty : t y = x := (congrArg p h).trans (LinearMap.congr_fun hp x)
    rw [← h, show e x = y from inj (e.symm_apply_apply x |>.trans ty.symm)]
  refine ⟨e,fun a x => inj (congrArg p ?_)⟩
  rw [eq]
  ext b
  change LinearMap.trace L V (ρ a * x * ρ b) = LinearMap.trace L W (σ a * e x * σ b)
  rw [LinearMap.trace_mul_cycle,LinearMap.trace_mul_cycle L (σ a), ← map_mul, ← map_mul,
    LinearMap.trace_mul_comm, LinearMap.trace_mul_comm L (σ _)]
  exact (congrFun (eq x) (b*a)).symm

/-- Brauer–Nesbitt with one irreducible representation. The equal
character condition alone forces the other action to be irreducible. -/
theorem equiv_of_trace :
    ∃ e : V ≃ₗ[L] W, ∀ a v, e (ρ a v) = σ a (e v) := by
  obtain ⟨t,ht'⟩ := matching_operators ρ σ irr ht
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one L hv
  have ne : t (φ.smulRight v) ≠ 0 := by
    intro h
    have e := LinearMap.congr_fun (t.map_eq_zero_iff.mp h) v
    exact hv (by simpa [hφ] using e)
  obtain ⟨w,hw⟩ : ∃ w, t (φ.smulRight v) w ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  let f : V →ₗ[L] W :=
    (LinearMap.applyₗ w).comp (t.toLinearMap.comp (LinearMap.smulRightₗ φ))
  have intertwine (a : A) (x : V) : f (ρ a x) = σ a (f x) := by
    have h : φ.smulRight (ρ a x) = ρ a * φ.smulRight x := by ext; simp
    change t (φ.smulRight (ρ a x)) w = σ a (t (φ.smulRight x) w)
    rw [h, ht', Module.End.mul_apply]
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    refine (irr f.ker (fun a x h => ?_)).resolve_right fun h =>
      hw (show v ∈ f.ker from h.ge Submodule.mem_top)
    exact (intertwine a x).trans (by rw [show f x = 0 from h, map_zero])
  exact ⟨LinearEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_eq_of_trace ρ σ ht)).mp inj⟩,intertwine⟩

theorem irreducible_of_trace (U : Submodule L W) (h : ∀ a : A, ∀ w ∈ U, σ a w ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨e, he⟩ := equiv_of_trace ρ σ irr ht
  let P := U.comap e.toLinearMap
  have stable (a : A) (v : V) (hv : v ∈ P) : ρ a v ∈ P :=
    show e (ρ a v) ∈ U from (he a v).symm ▸ h a (e v) hv
  rcases irr P stable with eq|eq
  · left
    apply bot_unique
    intro w hw
    obtain ⟨v,rfl⟩ := e.surjective w
    have : v = 0 := show v ∈ (⊥ : Submodule L V) from eq.le hw
    simp [this]
  · right
    apply top_unique
    intro w _
    obtain ⟨v,rfl⟩ := e.surjective w
    exact show v ∈ P from eq.ge Submodule.mem_top

end CatLib.ActionSpan
