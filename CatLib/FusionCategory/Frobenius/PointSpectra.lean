/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:47:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberSpectra

/-! # Comparing spectra from points of given degrees

The first coordinate is arithmetic Frobenius in the ambient group and
the second is the degree over the field of constants. The modulus on
ordinary first cohomology of a pure sheaf has upper bound q^(-1/2).
We retain all eigenvalues reaching this threshold.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap
set_option backward.isDefEq.respectTransparency false

variable {A B V W K L : Type} [Group A] [TopologicalSpace A]
  [Group B] [TopologicalSpace B] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [NormedField K] [NormedField L] {κ : ℂ →+* K} {ι : ℂ →+* L}
  {j : B →* A} {ρ : Representation ℂ A V} {τ : Representation ℂ A W}

def MatchingAt (D : Set (A × ℕ)) (ρ : Representation ℂ A V)
    (τ : Representation ℂ A W) : Prop :=
  ∀ a d, (a,d) ∈ D → (ρ a).charpoly = (τ a).charpoly

def PureOver (D : Set (A × ℕ)) (ρ : Representation ℂ A V) : Prop :=
  ∀ a d, (a,d) ∈ D → PureAt ρ a

def BoundedOver (D : Set (A × ℕ)) (ρ : Representation ℂ A V) (R : ℝ) : Prop :=
  ∀ a d, (a,d) ∈ D → ∀ z ∈ (ρ a).charpoly.roots, ‖z‖ ≤ R ^ d

def middleRadius (q : ℕ) : ℝ := (Real.sqrt q)⁻¹

theorem middleRadius_pos {q : ℕ} (h : 0 < q) : 0 < middleRadius q := by
  unfold middleRadius
  positivity

theorem middleRadius_pow {q d : ℕ} {z : ℂ} (h : 0 < q)
    (k : (q : ℝ)^d * ‖z‖^2 ≤ 1) : ‖z‖ ≤ middleRadius q ^ d := by
  have e : (Real.sqrt q ^ d)^2 = (q : ℝ)^d := by
    rw [← pow_mul,mul_comm d, pow_mul,Real.sq_sqrt (by positivity)]
  rw [← e,← mul_pow] at k
  have u : Real.sqrt q ^ d * ‖z‖ ≤ 1 := by nlinarith
  rw [middleRadius,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact u

omit [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A] in
theorem MatchingAt.powers {D : Set (A × ℕ)} (h : MatchingAt D ρ τ)
    {a : A} {d : ℕ} (m : (a,d) ∈ D) (n : ℕ) :
    character ρ (a^n) = character τ (a^n) := by
  unfold character
  rw [map_pow ρ,map_pow τ,power_trace_roots,power_trace_roots,h a d m]

namespace NormalInclusion

variable (N : NormalInclusion j)

def firstRoots (c : PlaceContinuous κ ρ) [FiniteDimensional ℂ (adicH1 κ (pull ρ j))]
    (a : A) := ((N.coefficients ρ).h1 (κ := κ) (c.comp N.continuous) a).charpoly.roots

def invariantRoots (ρ : Representation ℂ A V) (a : A) :=
  ((N.coefficients ρ).h0 a).charpoly.roots

def SameFirst (c : PlaceContinuous κ ρ) (d : PlaceContinuous ι τ) (a : A) (R : ℝ) : Prop :=
  ∃ (_ : FiniteDimensional ℂ (adicH1 κ (pull ρ j)))
    (_ : FiniteDimensional ℂ (adicH1 ι (pull τ j))),
    (N.firstRoots c a).filter (fun z => R ≤ ‖z‖) =
      (N.firstRoots d a).filter (fun z => R ≤ ‖z‖)

variable (κ ι) in
/-- Leading-spectrum comparison for pure systems on the total space. -/
def ComparesFirst (D : Set (A × ℕ)) (a : A) (R : ℝ) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ A V} {τ : Representation ℂ A W}
    (c : PlaceContinuous κ ρ) (d : PlaceContinuous ι τ),
    InvariantProjections (pull ρ j) → InvariantProjections (pull τ j) →
    PureOver D ρ → PureOver D τ → MatchingAt D ρ τ → N.SameFirst c d a R

variable (κ ι) in
/-- The base only needs a leading-spectrum comparison on invariants
for systems bounded in terms of the degrees of the points. -/
def ComparesInvariants (D : Set (A × ℕ)) (a : A) (R : ℝ) : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ A V} {τ : Representation ℂ A W},
    PlaceContinuous κ ρ → PlaceContinuous ι τ →
    BoundedOver D ρ R → BoundedOver D τ R → MatchingAt D ρ τ →
    (N.invariantRoots ρ a).filter (fun z => R ≤ ‖z‖) =
      (N.invariantRoots τ a).filter (fun z => R ≤ ‖z‖)

/-- One geometrically surjective curve suffices for the invariant term. -/
theorem invariant_pull {M H : Type} [Group M] [Group H] [TopologicalSpace M]
    [TopologicalSpace H] [CompactSpace M] [T2Space H] [IsTopologicalGroup H]
    {l : M →* H} (L : NormalInclusion l) (f : H →* A)
    (cover : (f.comp l).range = j.range) (ρ : Representation ℂ A V) (a : H) :
    L.invariantRoots (pull ρ f) a = N.invariantRoots ρ (f a) := by
  have eq : (pull (pull ρ f) l).invariants = (pull ρ j).invariants := by
    ext v
    constructor
    · intro m b
      obtain ⟨x,h⟩ := (show j b ∈ (f.comp l).range by rw [cover]; exact ⟨b,rfl⟩)
      change ρ (j b) v = v
      rw [← h]
      exact m x
    intro m x
    obtain ⟨b,h⟩ := (show f.comp l x ∈ j.range by rw [← cover]; exact ⟨x,rfl⟩)
    change ρ (f.comp l x) v = v
    rw [← h]
    exact m b
  let e := LinearEquiv.ofEq _ _ eq
  have he : e.conj ((L.coefficients (pull ρ f)).h0 a) =
      (N.coefficients ρ).h0 (f a) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  unfold invariantRoots
  rw [← he,e.charpoly_conj]

/-- Comparison on a group with trivial geometric part. -/
theorem trivial_first [Subsingleton B] (κ : ℂ →+* K) (ι : ℂ →+* L)
    (D : Set (A × ℕ)) (a : A) (R : ℝ) : N.ComparesFirst κ ι D a R := by
  intro V W _ _ _ _ _ _ ρ τ c d _ _ _ _ _
  have t {Y : Type} [AddCommGroup Y] [Module ℂ Y] {Z : Type} [NormedField Z]
      (e : ℂ →+* Z) (α : Representation ℂ B Y) : Subsingleton (adicH1 e α) := by
    have : Subsingleton (adicCocycles e α) := ⟨fun x y => adicCocycles.ext fun b => by
      rw [Subsingleton.elim b 1,adicCocycles.eval_one,adicCocycles.eval_one]⟩
    exact Function.Surjective.subsingleton (f := adicCocycles.mkClass e α) adicCocycles.onto
  have := t κ (pull ρ j)
  have := t ι (pull τ j)
  refine ⟨inferInstance,inferInstance,?_⟩
  simp [firstRoots,Subsingleton.elim (N.coefficients ρ |>.h1 (κ := κ) (c.comp N.continuous) a) 1,
    Subsingleton.elim (N.coefficients τ |>.h1 (κ := ι) (d.comp N.continuous) a) 1,
    charpoly_one,finrank_zero_of_subsingleton]

end NormalInclusion

end CatLib.Frobenius.External.Companion
