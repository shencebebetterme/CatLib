/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:24:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.LimitCoproduct

/-! # Uniqueness of a lifted one-dimensional character

A derivation at a character of the semisimple special fiber is inner,
and hence zero. Applying this to successive divided differences proves
that two lifts of the same character agree. We also record the parallel
argument for an idempotent operator reducing to the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {R k A H : Type*} [CommRing R] [Field k] [Ring A] [Algebra R A]
  [Ring H] [HopfAlgebra k H] {π : R →+* k} {t : R} {r : Reduction π A H}

/-- The scalar reduction has the singleton basis. -/
def scalars (π : R →+* k) : Reduction π R k where
  f := π.toSemilinearMap
  ι := Unit
  b := Basis.singleton Unit R
  c := Basis.singleton Unit k
  red _ := by rw [Basis.singleton_apply, Basis.singleton_apply]; exact map_one π

variable [IsAdicComplete (Ideal.span {t}) R]

theorem fixed_of_idempotent (h : Residue π t) (L : A →ₗ[R] A)
    (red : ∀ x, r.f (L x) = r.f x) (idem : ∀ x, L (L x) = L x) (x : A) : L x = x := by
  have step (x : A) : Congruent t (L x) x :=
    (r.kernel h _).mp (by rw [map_sub,red,sub_self])
  refine eq_of_congruent (t := t) r.b fun n => ?_
  induction n with
  | zero => simpa using step x
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := step a
    refine ⟨-b, ?_⟩
    rw [pow_succ,mul_smul,smul_neg,← hb,smul_neg,smul_sub,← map_smul,← ha,map_sub,idem]
    abel

variable [IsDomain R] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- A character of the special fiber lifts uniquely. -/
theorem character_unique (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (h : Residue π t) (nt : t ≠ 0) (ρ : H →ₐ[k] k)
    {f g : A →ₗ[R] R} (hf : ∀ x y, f (x*y) = f x * f y) (hg : ∀ x y, g (x*y) = g x * g y)
    (rf : ∀ x, π (f x) = ρ (r.f x)) (rg : ∀ x, π (g x) = ρ (r.f x)) : f = g := by
  have eq (n : ℕ) : ∀ x, Congruent (t^(n+1)) (f x) (g x) := by
    induction n with
    | zero =>
      intro x
      rw [pow_one]
      exact ((scalars π).kernel h _).mp (by
        change π (f x - g x) = 0
        rw [map_sub, rf, rg, sub_self])
    | succ n ih =>
      obtain ⟨F,hF⟩ := r.divide (t^(n+1)) (f-g) ih
      obtain ⟨u,hu⟩ := r.descend (scalars π) F
      have der := divided_derivation hr (s := scalars π) (fun x y => map_mul π x y) h
        (pow_ne_zero (n+1) nt) (f := f) (g := g) (F := F)
        (fun x y => by rw [hf]; exact .refl _) (fun x y => by rw [hg]; exact .refl _)
        hF (ρ := ρ) rf rg hu
      obtain ⟨a,ha⟩ := derivation_inner ρ u der
      intro x
      have zero : (scalars π).f (F x) = 0 := by
        rw [← hu, ha, mul_comm, sub_self]
      obtain ⟨b,hb⟩ := ((scalars π).kernel h _).mp zero
      refine ⟨b, ?_⟩
      rw [pow_succ, mul_smul, ← hb, ← hF]
      rfl
  exact LinearMap.ext fun x => eq_of_congruent (t := t) (scalars π).b fun n => eq n x

end CatLib.HopfLifting
