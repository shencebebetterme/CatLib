/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:40:47 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Models
public import CatLib.FusionCategory.Pointed.GroupRule
public import CatLib.Classification.RankFour.Modular.Primality
import CatLib.Classification.RankFour.Modular.Double
import CatLib.Classification.Modular.PrimeData
import CatLib.Modular.PositiveTwist

/-! # Prime pointed modular categories of small rank

A nonzero involution carrying semionic twist generates a nondegenerate
two-object subcategory. The determinant of its principal block detects
this directly. Conversely the rank factorization theorem shows that the
only possible proper modular factor in our range has rank two.
-/

@[expose] public section
noncomputable section

namespace ModularData.IsPremodularData

variable {I G F : Type*} [Fintype I] [DecidableEq I] [Group G] [DecidableEq G] [Field F]
  {N : I → I → I → ℕ} {dual : I → I} {one : I} {S : Matrix I I F} {d θ : I → F}

/-- In a prime group fusion rule of rank greater than two, the twist
on each involution squares to one. -/
theorem twist_sq_of_prime_group
    (h : IsPremodularData N dual one S d θ) (hp : IsPrimeData N one S)
    (hr : 2 < Fintype.card I) (e : G ≃ I) (hu : e 1 = one)
    (he : ∀ a b c, N (e a) (e b) (e c) = CatLib.FusionTable.ofMul G a b c)
    (g : G) (hg : g ^ 2 = 1) : θ (e g) ^ 2 = 1 := by
  by_cases h1 : g = 1
  · rw [h1, hu, h.hθ1, one_pow]
  rw [sq] at hg
  have ne : one ≠ e g := by rw [← hu]; exact e.injective.ne (Ne.symm h1)
  let K : Finset I := {one,e g}
  have mem (a : G) : e a ∈ K ↔ a = 1 ∨ a = g := by
    simp only [K, Finset.mem_insert, Finset.mem_singleton, ← hu, e.apply_eq_iff_eq]
  have closed : ∀ i j l, i ∈ K → j ∈ K → N i j l ≠ 0 → l ∈ K := by
    intro i j l
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    obtain ⟨c,rfl⟩ := e.surjective l
    simp only [mem, he, CatLib.FusionTable.ofMul]
    rintro (rfl|rfl) (rfl|rfl) <;> simp [hg] <;> grind
  have mult (z : I) : N (e g) (e g) z = if z = one then 1 else 0 := by
    obtain ⟨c,rfl⟩ := e.surjective z
    rw [he, CatLib.FusionTable.ofMul, hg, ← hu]
    exact if_congr (eq_comm.trans e.apply_eq_iff_eq.symm) rfl rfl
  have hd : d (e g) * d (e g) = 1 := by
    have v := h.hS one (e g) (e g)
    rw [h.hsymm one (e g), h.hone] at v
    simpa [mult, h.hd1, h.hone] using v
  have ht : θ (e g) ^ 2 * S (e g) (e g) = 1 := by
    simpa [sq, mult, h.hd1, h.hθ1] using h.hθ (e g) (e g)
  by_contra hn
  have det : IsUnit (Matrix.of fun a b : K => S a b).det := by
    rw [det_block_pair S ne, h.hone, h.hd1, one_mul, h.hsymm one (e g), h.hone, hd,
      isUnit_iff_ne_zero, sub_ne_zero]
    intro heq
    exact hn (by simpa [heq] using ht)
  rcases hp K (by simp [K]) closed det with a | a
  · exact ne (a _ (by simp [K])).symm
  · have eq : K = Finset.univ := Finset.eq_univ_of_forall a
    have c : Fintype.card I = 2 :=
      Finset.card_univ.symm.trans ((congrArg Finset.card eq.symm).trans (Finset.card_pair ne))
    omega

end ModularData.IsPremodularData

namespace CatLib.LowRankPointed

open CategoryTheory MonoidalCategory FusionCenter PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}
  {G : Type*} [CommGroup G] {x : G → C} (hx : TensorCategory.IsGroupOfSimples x)
  {q : G → ℂˣ} (hq : ∀ g, (β_ (x g) (x g)).hom = (q g : ℂ) • 𝟙 _)
include hx hq in
/-- The categorical prime test is independent of all dimension signs. -/
theorem prime_iff_on_simples (hm : r.IsModular ℂ)
    (lo : 2 ≤ Nat.card G) (hi : Nat.card G ≤ 5) :
    r.IsPrimeModular ℂ ↔ (Nat.card G = 4 → ∀ g : G, g ^ 2 = 1 → q g ^ 2 = 1) := by
  classical
  let := SimpleClass.fintype ℂ C
  have rank : Nat.card (SimpleClass C) = Nat.card G := Nat.card_congr hx.labels.symm
  have sqtw (g : G) : twistScalar ℂ r (hx.labels g) ^ 2 = ((q g ^ 2 : ℂˣ) : ℂ) := by
    rw [twistScalar_of_iso r _ (hx.repIso g) (twist_of_self ℂ hx r hq g),
      mul_pow, ← Units.val_pow_eq_pow_val, dimensionSign_sq, Units.val_one, one_mul,
      Units.val_pow_eq_pow_val]
  constructor
  · intro hp h4 g hg
    have hr : 2 < Fintype.card (SimpleClass C) := by
      rw [← Nat.card_eq_fintype_card, rank, h4]
      decide
    have ht := (premodularData r).twist_sq_of_prime_group
      ((r.isPrimeModular_iff (k := ℂ)).mp hp).2 hr hx.labels (hx.labels_one ℂ) (hx.rule ℂ) g hg
    apply Units.ext
    rw [← sqtw]
    exact ht
  · intro ht
    by_cases h4 : Nat.card G = 4
    · apply RibbonStructure.isPrimeModular_of_rank_four hm (rank.trans h4)
      intro i hne _ hclose
      obtain ⟨g,rfl⟩ := hx.labels.surjective i
      have hn : g ≠ 1 := by intro he; exact hne ((congrArg hx.labels he).trans (hx.labels_one ℂ))
      have hg : g ^ 2 = 1 := by
        have h := hclose (hx.labels (g*g)) (by rw [hx.rule ℂ]; simp [FusionTable.ofMul])
        rw [← hx.labels_one ℂ] at h
        rw [sq]
        rcases h with h | h
        · exact hx.labels.injective h
        · exact (hn (mul_eq_right.mp (hx.labels.injective h))).elim
      refine ⟨?_,?_⟩
      · rw [hx.rule ℂ, FusionTable.ofMul, ← sq, hg, ite_eq_right hn.symm]
      · rw [sqtw, ht h4 g hg, Units.val_one]
        norm_num
    · apply RibbonStructure.isPrimeModular_of_prime_rank hm
      rw [rank]
      interval_cases Nat.card G <;> first | decide | contradiction

theorem rank_bounds (a : Label) : 2 ≤ a.rank ∧ a.rank ≤ 5 := by
  obtain ⟨s,i⟩ := a
  change 2 ≤ s.rank ∧ s.rank ≤ 5
  cases s <;> decide +kernel

/-- At rank four exactly the three products of semions are excluded.
The other two Klein forms and all cyclic forms are prime. -/
theorem RibbonLabel.prime_iff (a : RibbonLabel) :
    letI := BraidedFusionCategory.ofExisting ℂ a.label.Model
    a.ribbon.IsPrimeModular ℂ ↔ a.label.Prime := by
  let := BraidedFusionCategory.ofExisting ℂ a.label.Model
  have h : 2 ≤ Nat.card a.label.1.G ∧ Nat.card a.label.1.G ≤ 5 := by
    rw [Shape.card]
    exact rank_bounds a.label
  rw [prime_iff_on_simples a.label.groupOfSimples (q := a.label.form.q) a.label.self
    a.modular h.1 h.2, a.label.prime_iff, Shape.card]
  exact Iff.rfl

end CatLib.LowRankPointed
