/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:09:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeOrbitField
public import CatLib.FusionCategory.Frobenius.RepeatedConstituent

/-! # Joint restrictions on the surviving actors in the generator reduction -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ
open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l m : ℕ}
variable {g : SimpleClass C}

include hs in
theorem of_stationary_cross (h : FibonacciLoop a)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (motion : DyadicMotion (d g ^ 2)) (prime : m.Prime)
    (size : (univ.filter (· ∈ piece C (n+1) x)).card = 2*m)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ finrank ℚ (orbitSpan (n+1) x))
    (hb : b ∈ T (n+1)) (fixed : ¬ DyadicMotion (d b ^ 2))
    (cross : ¬ WithinPairs h (n+1) x b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,Q,hw,_,hx,k⟩ := Residue.common_kernel p hs s x fail
  obtain ⟨q,test⟩ := common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun hit => hit hx
  have two := prime_two p hs h k test out prime size full
  obtain ⟨σ,move⟩ := moving_actor_powers motion
  exact fixed ⟨σ^2,fun j e => cross (within_pairs p hs h full two
    ((fixed_square p hs h two prime size full σ (move _) hb j).mp e))⟩

def PrimePattern (h : FibonacciLoop a) (σ : ℂ ≃ₐ[ℚ] ℂ) (n : ℕ) (x : I) : Prop :=
  degree (unitActors n x) = 2 ∧
  (∀ b, (B).Generated (smallActors n) b → WithinPairs h n x b) ∧
  ∀ b ∈ T n, ∀ j : ℕ, ((σ^(2^j : ℕ)) (d b ^ 2) = d b ^ 2 ↔ b ∈ unitActors n x) ∧
    ∀ y ∈ piece C n x, ((σ^(2^j : ℕ)) (d b ^ 2) = d b ^ 2 ↔
      ∀ z, (B).Occurs b y z → z = y ∨ z = h.mate y)

def Restrictions (V : Set I) : Prop :=
  ∃ (a : I) (h : FibonacciLoop a) (σ : ℂ ≃ₐ[ℚ] ℂ), ∀ n x, x ∉ V →
    degree (unitActors (n+1) x) ≤ (survivors V n x).card ∧
    (survivors V n x).card + degree (unitActors (n+1) x) ≤
      (univ.filter (· ∈ piece C (n+1) x)).card ∧
    (HasCubic C → 6 ≤ (survivors V n x).card ∧ (survivors V n x).card + 6 ≤
      (univ.filter (· ∈ piece C (n+1) x)).card) ∧
    ((univ.filter (· ∈ piece C (n+1) x)).card ≤ finrank ℚ (orbitSpan (n+1) x) →
      (¬ T (n+1) ⊆ (B).Generated (smallActors (n+1))) ∧
      (∀ m : ℕ, m.Prime → (univ.filter (· ∈ piece C (n+1) x)).card = 2*m →
        PrimePattern h σ (n+1) x) ∧
      ((survivors V n x).card ≤ 4 →
        ∃ b ∈ T (n+1), (∃ j ∈ V, 2 ≤ product b x j) ∧
          d b ∉ space (unitActors (n+1) x) ∧
          ∀ y ∈ piece C (n+1) x, ∃ z, (B).Occurs b y z ∧ z ≠ y ∧ z ≠ h.mate y))

include hs in
theorem restrictions (h : FibonacciLoop a) (motion : DyadicMotion (d g ^ 2))
    (k : ReductionKernel s V Q) (test : Test V l) : Restrictions V := by
  obtain ⟨σ,move⟩ := moving_actor_powers motion
  refine ⟨a,h,σ^2,fun n x out => ?_⟩
  obtain ⟨lo,hi⟩ := bounds p hs k test out n
  refine ⟨lo,hi,cubic_both p hs h k test out n,fun full => ⟨?_,?_,?_⟩⟩
  · intro gen
    apply k.miss out
    rw [sq,mul_div_assoc]
    exact (intrinsicDimension_isIntegral s).mul (of_small_generators p hs s full gen)
  · intro m prime size
    have two := prime_two p hs h k test out prime size full
    refine ⟨two,fun b hb => ?_,fun b hb j => ⟨fixed_square p hs h two prime size full σ
      (move _) hb j,fun y hy => stationary_iff p hs h two prime size full σ (move _) hb hy j⟩⟩
    exact within_pairs p hs h full two
      ⟨(B).generated_subset (closed_stage (B) _) (fun _ t => t.1) hb,
        extend (fun _ t => t.1) (fun _ t => (small_sub p hs full t).2) hb⟩
  intro few
  obtain ⟨b,hb,j,hj,big⟩ := h.repeated p hs test out full few
  have outside : b ∉ unitActors (n+1) x := by
    intro mem
    have nz : product b x j ≠ 0 := by omega
    have occ := (Perron.occurs b x j).mpr (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp nz))
    exact k.separates x out hj (mem.2 x ((piece_eq_iff _ _ _).mp rfl) j occ).1
  exact ⟨b,hb,⟨j,hj,big⟩,fun e => outside ((saturated p hs full hb).mpr e),
    fun _ hy => leaves_every_pair p hs h full hb outside hy⟩

end OrbitDegree
end CatLib.Frobenius.Tower
