/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:01:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EvaluationLimits

/-! # Equations for spaces of evaluations on a tame cover of a line

For each marked point recenter the coordinate and decompose a
function using the p-th power basis. Intersecting these descriptions
recovers the simultaneous pole constraints. The form of these equations
is independent of the covering field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Evaluation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Filter
variable {T I D B K : Type} [Field K] {u : Ultrafilter T}
local notation "Ω" => Germ (u : Filter T) K
local notation "π₀" => Germ.coeRingHom (R := K) (u : Filter T)

variable {p : ℕ} {r : D → B → Fin p → D}

def Equations (p : ℕ) (r : D → B → Fin p → D) (a : B → I → K)
    (U : D → Submodule K (I → K)) : Prop :=
  ∀ d v, v ∈ U d ↔ ∀ b, ∃ w : Fin p → I → K,
    (∀ j, w j ∈ U (r d b j)) ∧ ∀ i, v i = ∑ j : Fin p, (a b i)^(j : ℕ) * (w j i)^p

omit [Field K] in
private theorem apply_sum {L : Type} [Field L] (f : L →+ L) (s : Fin p → L) :
    f (∑ j, s j) = ∑ j, f (s j) := map_sum f _ _

theorem Equations.recovered {L : Type} [Field L] [Algebra L K] {a : B → I → K}
    {U : D → Submodule K (I → K)} (eq : Equations p r a U)
    (m : ∀ b i, a b i ∈ Set.range (algebraMap L K)) : Recovered L p U := by
  intro f g lin pow_u keep d v hv
  apply (eq _ _).mpr
  intro b
  obtain ⟨w,h,e⟩ := (eq _ _).mp hv b
  refine ⟨fun j i => f (w j i),fun j => keep _ _ (h j),fun i => ?_⟩
  rw [e i,apply_sum]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨z,u⟩ := m b i
  rw [← u,← map_pow,lin,pow_u]

variable [Finite I] [Finite B]
    {a : T → B → I → K} {U : T → D → Submodule K (I → K)}

theorem Equations.limit (eq : ∀ᶠ t in (u : Filter T), Equations p r (a t) (U t)) :
    Equations p r (fun b => limVec u fun t => a t b)
      (fun d => Evaluation.limit u fun t => U t d) := by
  intro d v
  obtain ⟨v,rfl⟩ := limVec_onto u v
  rw [mem_limit]
  constructor
  · intro hv b
    obtain ⟨w,hw⟩ := choose_eventually ((eq.and hv).mono
      fun t h => (h.1 d (v t)).mp h.2 b)
    refine ⟨fun j => limVec u fun t => w t j,fun j =>
      mem_limit.mpr (hw.mono fun t h => h.1 j),fun i => ?_⟩
    have e : π₀ (fun t => v t i) =
        π₀ (fun t => ∑ j : Fin p, (a t b i)^(j : ℕ) * (w t j i)^p) :=
      Germ.coe_eq.mpr (hw.mono fun t h => h.2 i)
    unfold limVec
    rw [e,lim_sum]
    rfl
  intro hv
  have ok (b) : ∀ᶠ t in (u : Filter T), ∃ w : Fin p → I → K,
      (∀ j, w j ∈ U t (r d b j)) ∧ ∀ i, v t i = ∑ j : Fin p, (a t b i)^(j : ℕ) * (w j i)^p := by
    obtain ⟨w,hw,e⟩ := hv b
    choose y hy using fun j => limVec_onto u (w j)
    have m : ∀ᶠ t in (u : Filter T), ∀ j, y j t ∈ U t (r d b j) :=
      eventually_all.mpr fun j => mem_limit.mp (by rw [hy j]; exact hw j)
    have k : ∀ᶠ t in (u : Filter T), ∀ i, v t i =
        ∑ j : Fin p, (a t b i)^(j : ℕ) * (y j t i)^p := by
      apply eventually_all.mpr
      intro i
      apply (Germ.coe_eq (f := fun t => v t i)
        (g := fun t => ∑ j : Fin p, (a t b i)^(j : ℕ) * (y j t i)^p)).mp
      have q := e i
      simp_rw [← hy] at q
      exact q.trans (lim_sum (u := u) (x := fun t (j : Fin p) => (a t b i)^(j : ℕ) * (y j t i)^p)).symm
    exact (m.and k).mono fun t h => ⟨fun j => y j t,h⟩
  exact (eq.and (eventually_all.mpr ok)).mono fun _ h => (h.1 _ _).mpr h.2

variable [Finite D] [Fact p.Prime] [CharP K p] [IsAlgClosed K]
    {h : T → K →+* K} {L : Type} [Field L] [IsAlgClosed L]

/-- In a limit over which the coefficient endomorphism fixes the
algebraic parameters, it preserves the spaces for almost every index.
The spaces may be chosen independently at each index. -/
theorem uniform [Algebra L (Germ (u : Filter T) K)]
    (m : ∀ b i, π₀ (fun t => a t b i) ∈ Set.range (algebraMap L Ω))
    (fix : ∀ c, lift h (algebraMap L Ω c) = algebraMap L Ω c)
    (r : D → B → Fin p → D) :
    ∀ᶠ t in (u : Filter T), ∀ U, Equations p r (a t) U → ∀ d, Preserves (U d) (h t) := by
  let const : K →+* Ω := (π₀).comp (Pi.constRingHom T K)
  have : CharP Ω p := charP_of_injective_ringHom const.injective p
  have : IsAlgClosed Ω := closed
  apply (u.em _).resolve_right
  intro b
  simp only [not_forall,exists_prop] at b
  obtain ⟨U,bad⟩ := choose_eventually b
  have eq := Equations.limit (bad.mono fun _ s => s.1)
  have z : ∀ᶠ t in (u : Filter T), ∀ d, Preserves (U t d) (h t) := by
    refine eventually_all.mpr fun d => eventually_preserves ?_
    exact (eq.recovered m).invariant fix d
  obtain ⟨t,⟨⟨_,d,no⟩,y⟩⟩ := (bad.and z).exists
  exact no (y d)

end CatLib.Frobenius.External.Companion.Evaluation
