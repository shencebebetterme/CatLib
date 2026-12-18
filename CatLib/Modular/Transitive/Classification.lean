/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:39:41 +08:00
-/
module

public import CatLib.Modular.Transitive.Support
public import CatLib.Modular.Transitive.Row
public import Mathlib.Data.Nat.ChineseRemainder

/-! # Transitivity characterized by the modular data of the prime factors -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix AddChar
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ



attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

attribute [local instance] subBraided subLabels

theorem agree_join (χ η : GrothendieckRing C →+* ℂ) {A B : Sub}
    (common : ∀ i ∈ A, i ∈ B → i = u)
    (ha : ∀ i ∈ A, χ (simpleBasis ℂ i) = η (simpleBasis ℂ i))
    (hb : ∀ i ∈ B, χ (simpleBasis ℂ i) = η (simpleBasis ℂ i)) :
    ∀ i ∈ (A ⊔ B), χ (simpleBasis ℂ i) = η (simpleBasis ℂ i) := by
  intro i hi
  obtain ⟨a,b,aa,bb,pos⟩ := (A.mem_sup_iff_simple_product B i).mp hi
  let := simple_tensorProduct common ((A.simple_rep a).mpr aa) ((B.simple_rep b).mpr bb)
  obtain ⟨f,nz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  let := isIso_of_hom_simple nz
  have e : simpleBasis ℂ i = simpleBasis ℂ a * simpleBasis ℂ b := by
    rw [simpleBasis_apply,simpleBasis_apply,simpleBasis_apply,GrothendieckRing.of_iso (asIso f),
      GrothendieckRing.of_tensor]
  rw [e,map_mul,map_mul,ha a aa,hb b bb]

theorem agree_all {s : Set (Sub)} (factor : Factorization ⊤ s)
    (nd : ∀ A ∈ s, A ⊓ A.centralizer = V) (χ η : GrothendieckRing C →+* ℂ)
    (same : ∀ A ∈ s, ∀ i ∈ A, χ (simpleBasis ℂ i) = η (simpleBasis ℂ i)) :
    ∀ i : L, χ (simpleBasis ℂ i) = η (simpleBasis ℂ i) := by
  have step (t : Finset (Sub)) (sub : (t : Set (Sub)) ⊆ s) :
      ∀ i ∈ (t.sup id), χ (simpleBasis ℂ i) = η (simpleBasis ℂ i) := by
    induction t using Finset.induction_on with
    | empty =>
      intro i hi
      rw [Finset.sup_empty] at hi
      have e : i = u := (bot_le : (⊥ : Sub) ≤ V) hi
      rw [e,simpleBasis_apply,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),
        GrothendieckRing.of_unit,map_one,map_one]
    | @insert A t ne ih =>
      have a : A ∈ s := sub (Finset.mem_insert_self A t)
      have b : (t : Set (Sub)) ⊆ s := fun i hi => sub (Finset.mem_insert_of_mem hi)
      have le : t.sup id ≤ A.centralizer := Finset.sup_le fun B hB =>
        factor.commute (b hB) a (by rintro rfl;contradiction)
      rw [Finset.sup_insert]
      apply agree_join χ η _ (same A a) (ih b)
      intro i hi hj
      have w : i ∈ A ⊓ A.centralizer := ⟨hi,le hj⟩
      rw [nd A a] at w
      exact w
  let t := factor.finite.toFinset
  have eq : t.sup id = ⊤ := top_unique (factor.generate.2 fun A ha =>
    Finset.le_sup (f := id) (show A ∈ t from factor.finite.mem_toFinset.mpr ha))
  exact fun i => step t (fun _ e => factor.finite.mem_toFinset.mp e) i (by rw [eq];trivial)

theorem glued {s : Set (Sub)} (factor : Factorization ⊤ s)
    (model : ∀ A ∈ s, Modeled r A) (inj : Set.InjOn (factorLevel r) s)
    (χ : GrothendieckRing C →+* ℂ) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i : L, σ (d i) = χ (simpleBasis ℂ i) := by
  let := factor.finite.fintype
  let n (A : s) := factorLevel r A.val
  have prime (A : s) : Nat.Prime (n A) := (model _ A.2).2.some.prime
  choose a cop move using fun A : s => (model _ A.2).local_move χ
  have pair : Set.Pairwise (Set.univ : Set s) (fun A B => Nat.Coprime (n A) (n B)) := by
    intro A _ B _ ne
    exact (Nat.coprime_primes (prime A) (prime B)).mpr (fun eq => ne (Subtype.ext (inj A.2 B.2 eq)))
  let b := Nat.chineseRemainderOfFinset a n Finset.univ (fun A _ => (prime A).ne_zero)
    (by simpa using pair)
  have c : Nat.Coprime (∏ A, n A) b.val := Nat.coprime_prod_left_iff.mpr fun A _ =>
    (show Nat.Coprime b.val (n A) from (b.property A (Finset.mem_univ A)).gcd_eq.trans
      (cop A).symm.gcd_eq_one).symm
  obtain ⟨σ,pow⟩ := CyclotomicProjection.power_automorphism
    (Finset.prod_pos fun A _ => (prime A).pos) c
  let η := σ.toRingHom.comp (hopfLinkCharacter r u)
  have val (i : L) : η (simpleBasis ℂ i) = σ (d i) := congrArg σ (vacuum r i)
  refine ⟨σ,fun i => (val i).symm.trans (agree_all factor ?_ η χ ?_ i)⟩
  · intro A ha
    exact A.nondegenerate_iff_inf_centralizer.mp
      ((A.restrictRibbon r).isModular_iff_isMugerNondegenerate.mp (model _ ha).1)
  intro A ha j hj
  rw [val]
  let B : s := ⟨A,ha⟩
  apply move B σ _ j hj
  intro z hz
  have dv := Finset.dvd_prod_of_mem n (Finset.mem_univ B)
  rw [pow _ (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hz).trans dv))]
  exact pow_eq_pow_of_modEq (b.property B (Finset.mem_univ _)) hz

/-- The modular-data form of Ng–Wang–Zhang 6.5. The factors are actual
fusion subcategories with their inherited ribbons. -/
theorem classification (hm : r.IsModular ℂ) :
    Action r ↔ ∃ s : Set (Sub), Factorization ⊤ s ∧
      Set.InjOn (factorLevel r) s ∧ ∀ A ∈ s, Modeled r A := by
  constructor
  · intro h
    exact ⟨_,h.canonical,h.distinct_levels,fun _ p => h.factor_model p⟩
  rintro ⟨s,f,inj,m⟩
  refine ⟨hm,fun i => ?_⟩
  obtain ⟨σ,e⟩ := glued f m inj (hopfLinkCharacter r i)
  exact ⟨σ,fun j => (e j).trans (hopf r i j)⟩

end CatLib.Transitive
