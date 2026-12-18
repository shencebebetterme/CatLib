/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:16:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleConjugacy
public import CatLib.FusionCategory.Frobenius.RepeatedPerron

/-! # Restrictions on every actor at a stage admitting a three-label orbit -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C
variable (p : PivotalStructure C) (hs : p.IsSpherical) {i : SimpleClass C}
local notation "δ" => fun j : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep j)
local notation "f" => Perron.f

theorem Triple.natural_of_fixed (h : Triple n x y z) (ha : a ∈ T n) (fixed : ¬ h.Mixes a) :
    ∃ m : ℕ, f a = m := by
  have r := Perron.row a x
  rw [h.sum ha (w := x) (h.mem 0) _ (by
    intro j e
    have z : Perron.N a x j = 0 := by
      unfold product at e
      unfold Perron.N
      exact_mod_cast e
    rw [z,zero_mul])] at r
  have zero (j : Fin 3) (ne : 0 ≠ j) : Perron.N a x (h.labels j) = 0 := by
    have eq : product a x (h.labels j) = 0 := by
      by_contra nz
      exact fixed ⟨0,j,ne,nz⟩
    unfold product at eq
    unfold Perron.N
    exact_mod_cast eq
  rw [show Perron.N a x y = 0 from zero 1 (by decide),
    show Perron.N a x z = 0 from zero 2 (by decide),zero_mul,zero_mul,add_zero,add_zero] at r
  exact ⟨N a.rep x.rep x.rep,mul_right_cancel₀ (Perron.pos x).ne' r.symm⟩

include hs in
theorem Triple.nonrational (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    (ha : a ∈ T n) (mix : h.Mixes a) (q : ℚ) : δ a ^ 2 ≠ q := by
  obtain ⟨σ,move⟩ := h.mixing_moves p hs motion ha mix
  intro e
  have sq : σ (δ a) ^ 2 = δ a ^ 2 := by rw [← map_pow,e,map_ratCast]
  apply move
  rw [pow_two,AlgEquiv.mul_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with r|r
  · rw [r,r]
  rw [r,map_neg,r,neg_neg]

include hs in
theorem Triple.mixes_iff (h : Triple n x y z) (motion : DyadicMotion (d i ^ 2))
    (ha : a ∈ T n) : h.Mixes a ↔ Irrational (f a ^ 2) := by
  obtain ⟨σ,eq⟩ := h.perron_conjugate p hs motion
  constructor
  · rintro mix ⟨q,hq⟩
    apply h.nonrational p hs motion ha mix q
    apply σ.injective
    rw [map_pow,eq a ha,map_ratCast,← Complex.ofReal_pow,← hq,Complex.ofReal_ratCast]
  intro irr
  by_contra fixed
  obtain ⟨m,e⟩ := h.natural_of_fixed ha fixed
  exact irr ⟨(m : ℚ)^2,by simp [e]⟩

def ActionTest (p : PivotalStructure C) (V : Set I) (l : ℕ) : Prop :=
  (∀ x y z : I, Triple 1 x y z → ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a : I, σ (d a ^ 2) = (f a : ℂ) ^ 2) ∧
  ∀ n (x y z : I) (h : Triple (n+1) x y z),
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a ∈ T (n+1), σ (pivotalDimension ℂ p a.rep) = (f a : ℂ)) ∧
    ∀ a ∈ T (n+1), (¬ h.Mixes a ∧ ∃ m : ℕ, f a = m) ∨
      (h.Mixes a ∧ Irrational (f a ^ 2) ∧ cyclicMinor a x y z ≠ 0 ∧
        (x ∉ V → 3 ≤ |cyclicMinor a x y z| ∧ 5 < f a ^ 2 ∧
          (∃ j ∈ piece C (n+1) x, ∃ k ∈ piece C (n+1) x, 2 ≤ N a.rep j.rep k.rep) ∧
          ∀ m : ℤ, cyclicMinor a x y z ∣ m * 2 → (l : ℤ) ∣ m))

include hs in
theorem Test.actions (test : Test V l) (motion : DyadicMotion (d i ^ 2)) (two : g = 2) :
    ActionTest p V l := by
  refine ⟨fun _ _ _ h => h.first_conjugate p hs motion,fun n x y z h =>
    ⟨h.perron_conjugate p hs motion,fun a ha => ?_⟩⟩
  have hm := h.mixes_iff p hs motion ha
  by_cases mix : h.Mixes a
  · have ne := h.cyclic_ne p hs motion ha mix
    refine .inr ⟨mix,hm.mp mix,ne,fun out => ?_⟩
    have rep := h.repeated test out two ha ne
    refine ⟨h.large_minor test out two ha ne,?_,rep,fun m dvd => h.cyclic_dvd test out ha
      (by rw [two]; exact dvd)⟩
    obtain ⟨j,_,k,_,large⟩ := rep
    exact five_lt_of_repeated p hs (fun m => by
      simpa using h.nonrational p hs motion ha mix (m : ℚ)) large
  exact .inl ⟨mix,h.natural_of_fixed ha mix⟩

include hs in
theorem of_small_triple (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (motion : DyadicMotion (d i ^ 2)) (two : g = 2) (h : Triple (n+1) x y z)
    (ha : a ∈ T (n+1)) (nonint : ∀ m : ℕ, f a ≠ m) (small : f a ^ 2 ≤ 5) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,r,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  rcases ((Test.actions p hs t motion two).2 n x y z h).2 a ha with ⟨_,m,e⟩ | ⟨_,_,_,big⟩
  · exact nonint m e
  exact small.not_gt (big (fun e => e hx)).2.1

end PrimeOrbit
end CatLib.Frobenius.Tower
