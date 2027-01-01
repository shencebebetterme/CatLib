/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:37:31 +08:00
-/
import integrations.gln.DegreeSeparation

/-! # Degree pairings as finite sums of evaluation functionals -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open Cv B2 Cv.WhittakerUnfolding HeckeRootBoundMain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {x : P ka K}

theorem Admissible.lin {A B : ResidueVectorForm Om x k}
    (a : Admissible F x A) (b : Admissible F x B) (c : Om) : Admissible F x (c • A + B) := by
  refine ⟨fun ξ => c0_lin (a.cusp ξ) (b.cusp ξ) c,?_,?_⟩
  · obtain ⟨a0,a1⟩ := (forall_ym_lc_iff_lYm A).1 a.lower
    obtain ⟨b0,b1⟩ := (forall_ym_lc_iff_lYm B).1 b.lower
    exact (forall_ym_lc_iff_lYm _).2 ⟨by simp [a0,b0],fun g h ξ => by simp [a1,b1]⟩
  · intro g h ξ hh
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a.right _ _ _ hh,b.right _ _ _ hh]
    ring

theorem Admissible.zero : Admissible F x (0 : ResidueVectorForm Om x k) := by
  refine ⟨fun ξ => ⟨lvl_nonneg,by simp,by simp,?_⟩,(forall_ym_lc_iff_lYm _).2
    ⟨by simp,by simp⟩,by simp⟩
  intro j _ _ g _
  exact ⟨0,by simp⟩

def space (F : AdditiveCharacterFrame ka K Om) (x : P ka K) (k : ℕ) :
    Submodule Om (ResidueVectorForm Om x k) where
  carrier := {D | Admissible F x D}
  zero_mem' := Admissible.zero
  add_mem' {A B} a b := by
    change Admissible F x (A+B)
    simpa using Admissible.lin (A := A) (B := B) a b 1
  smul_mem' c A a := by
    change Admissible F x (c • A)
    simpa using Admissible.lin (A := A) a Admissible.zero c

def value (F : AdditiveCharacterFrame ka K Om) (x : P ka K)
    (g : Fam ka K (k+1)) (ξ : Fin (k+1) → Lo.κ x.1) : Module.Dual Om (space F x k) where
  toFun D := D.val g ξ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pairing (F : AdditiveCharacterFrame ka K Om) (x : P ka K)
    (d : ℤ) (φ D : ResidueVectorForm Om x k) : Om :=
  DegreeClassIntegral (lvl F x) d (fun h => ∑ᶠ ξ, D h ξ * φ h ξ)

variable [Finite ka] [CharZero Om] [Fintype (Lo.κ x.1)]

def columns (hK : B.IsFunField ka K) (F : AdditiveCharacterFrame ka K Om) (x : P ka K)
    (k : ℕ) (d : ℤ) : Finset (Cls (lvl F x) (k+1)) :=
  (Modular.support hK (E := Om) (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (k+1) (lvl F x) d).toFinset

def functional (hK : B.IsFunField ka K) (F : AdditiveCharacterFrame ka K Om)
    (x : P ka K) [Fintype (Lo.κ x.1)] (d : ℤ) (φ : ResidueVectorForm Om x k) :
    Module.Dual Om (space F x k) :=
  ∑ c ∈ columns hK F x k d, ∑ ξ : Fin (k+1) → Lo.κ x.1,
    (φ (Quot.out c) ξ / (Nat.card {γ // IsInPrincipalCongruenceLevel (lvl F x)
      ((Quot.out c)⁻¹ * cst γ * Quot.out c)} : Om)) • value F x (Quot.out c) ξ

theorem functional_apply (hK : B.IsFunField ka K) (d : ℤ)
    (φ : ResidueVectorForm Om x k) (D : space F x k) :
    functional hK F x d φ D = pairing F x d φ D.val := by
  have h : Admissible F x D.val := D.property
  unfold functional pairing DegreeClassIntegral
  rw [finsum_eq_sum_of_support_subset _ (s := columns hK F x k d)]
  · rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [columns,Set.Finite.mem_toFinset] at hc
    have a := hc.1
    have b := hc.2.1
    simp only [a,b,and_self,finsum_eq_sum_of_fintype,finsum_true,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ξ _
    change _ * D.val _ _ = _
    ring
  · intro c hc
    rw [columns,Finset.mem_coe,Set.Finite.mem_toFinset]
    by_contra hn
    apply hc
    dsimp only
    rw [finsum_eq_if]
    split_ifs with a
    swap
    · rfl
    have z (ξ) : D.val (Quot.out c) ξ = 0 := by
      by_contra e
      exact hn ⟨a.1,a.2,_,h.cusp ξ,e⟩
    simp [z]

def integrate (hK : B.IsFunField ka K) (F : AdditiveCharacterFrame ka K Om)
    (x : P ka K) [Fintype (Lo.κ x.1)] (k : ℕ) (d : ℤ) :
    ResidueVectorForm Om x k →ₗ[Om] Module.Dual Om (space F x k) where
  toFun := functional hK F x d
  map_add' f g := by
    simp [functional,add_div,add_smul,Finset.sum_add_distrib]
  map_smul' c f := by
    simp [functional,Finset.smul_sum,smul_smul,mul_div_assoc]

theorem finite_image (hK : B.IsFunField ka K) (d : ℤ)
    (U : Submodule Om (ResidueVectorForm Om x k)) :
    FiniteDimensional Om (U.map (integrate hK F x k d)) := by
  let I := ↥(columns hK F x k d) × (Fin (k+1) → Lo.κ x.1)
  let ev : I → Module.Dual Om (space F x k) := fun i => value F x (Quot.out i.1.val) i.2
  have : FiniteDimensional Om (Submodule.span Om (Set.range ev)) :=
    FiniteDimensional.span_of_finite Om (Set.finite_range ev)
  have sub : U.map (integrate hK F x k d) ≤ Submodule.span Om (Set.range ev) := by
    rintro _ ⟨φ,_,rfl⟩
    change functional hK F x d φ ∈ _
    exact Submodule.sum_mem _ fun c hc => Submodule.sum_mem _ fun ξ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨c,hc⟩,ξ),rfl⟩)
  exact FiniteDimensional.of_injective (Submodule.inclusion sub) (Submodule.inclusion_injective sub)

open Lean in
run_cmd do
  for name in [``Admissible.lin,``Admissible.zero,``functional_apply,``finite_image] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
