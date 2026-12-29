/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:24:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.LargeSimple
public import CatLib.Models.FiniteGroupRepresentations.ClassNumber
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-!
# Ruling out a Klein four group of lines at dimension twenty

After symmetric reconstruction, the linear characters are all trivial
on squares. The regular character then fixes the one remaining character
on all nonidentity squares. These squares would make up a single
conjugacy class. An element of order five is conjugate to its square,
but the conjugator would have order dividing ten.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory FiniteGroupRepresentations
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem no_five {G : Type*} [Group G]
    (oneClass : ∀ a b : G, a ^ 2 ≠ 1 → b ^ 2 ≠ 1 → IsConj (a ^ 2) (b ^ 2))
    (x : G) (ord : orderOf x = 5) : False := by
  have sq : (x ^ 3) ^ 2 = x := by
    rw [← pow_mul,← pow_mod_orderOf,ord]
    exact pow_one _
  have ne (n : ℕ) (nd : ¬ 5 ∣ n) : x ^ n ≠ 1 :=
    fun e => nd (ord ▸ orderOf_dvd_iff_pow_eq_one.mpr e)
  have xn : x ≠ 1 := by simpa using ne 1 (by decide)
  have same (g : G) (ng : g ^ 2 ≠ 1) : IsConj x (g ^ 2) := by
    have c := oneClass (x ^ 3) g (by rwa [sq]) ng
    rw [sq] at c
    exact c
  have exp (g : G) : g ^ 10 = 1 := by
    rw [show 10 = 2 * 5 by decide,pow_mul]
    by_cases z : g ^ 2 = 1
    · rw [z,one_pow]
    obtain ⟨u,s⟩ := same g z
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [← s.orderOf_eq,ord])
  obtain ⟨g,c⟩ := same x (ne 2 (by decide))
  have action (n : ℕ) : SemiconjBy ((g : G) ^ n) x (x ^ (2 ^ n)) := by
    induction n with
    | zero => simp [SemiconjBy]
    | succ n ih =>
      rw [pow_succ' (g : G),pow_succ' 2,pow_mul x]
      exact (c.pow_right (2 ^ n)).mul_left ih
  have h := action 10
  rw [exp] at h
  change 1 * x = x ^ (2 ^ 10) * 1 at h
  rw [one_mul,mul_one,← pow_mod_orderOf,ord] at h
  have eq : x * x ^ 3 = x * 1 := by rw [← pow_succ',mul_one]; exact h.symm
  exact ne 3 (by decide) (mul_left_cancel eq)

variable {G : Type} [Group G] [Fintype G]

omit [Fintype G] in
private theorem line_character_sq (V : FDRep ℂ G)
    (d : Module.finrank ℂ V = 1) (x : G) :
    V.character (x ^ 2) = V.character x * V.character x := by
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d (V.ρ x)
  change LinearMap.trace ℂ V.V (V.ρ (x ^ 2)) =
    LinearMap.trace ℂ V.V (V.ρ x) * LinearMap.trace ℂ V.V (V.ρ x)
  rw [pow_two,map_mul,hc]
  simp [d,show (LinearMap.id : Module.End ℂ V.V) = 1 from rfl]

set_option quotPrecheck false
local notation "J" => SimpleClass (FDRep ℂ G)
local notation "u" => Residual.klein20.record

private theorem impossible (e : Fin 5 ≃ J)
    (tab : categoryTable ℂ e = (u).rule) (unit : e 0 = fusionUnitClass ℂ)
    (dims : ∀ i, Module.finrank ℂ (e i).rep = (u).profile.dims i)
    (order : Fintype.card G = 20) : False := by
  let := Fintype.ofEquiv (Fin 5) e
  have point (i : Fin 5) (ni : i ≠ 4) (x : G) : (e i).rep.character (x ^ 2) = 1 := by
    have d : Module.finrank ℂ (e i).rep = 1 :=
      (dims i).trans ((by decide : ∀ j, j ≠ 4 → (u).profile.dims j = 1) _ ni)
    have row : ∀ j, (u).rule i i j = if j = 0 then 1 else 0 :=
      (by decide +kernel : ∀ k, k ≠ 4 → ∀ j, (u).rule k k j = if j = 0 then 1 else 0) _ ni
    have eq := character_sum_simples ((e i).rep ⊗ (e i).rep) x
    rw [FDRep.char_tensor,Pi.mul_apply,← e.sum_comp] at eq
    change _ = ∑ j : Fin 5, (categoryTable ℂ e i i j : ℂ) * (e j).rep.character x at eq
    rw [line_character_sq _ d,eq,tab]
    simp [row,unit,FDRep.char_iso (fusionUnitClassRepIso (C := FDRep ℂ G) ℂ),unit_character]
  have last (x : G) (ne : x ^ 2 ≠ 1) : (e 4).rep.character (x ^ 2) = -1 := by
    have eq := regular_character_sum ne
    rw [← e.sum_comp,Fin.sum_univ_five] at eq
    have d (i : Fin 5) : Module.finrank ℂ (e i).rep = ![1,1,1,1,4] i :=
      (dims i).trans ((by decide : ∀ j, (u).profile.dims j = ![1,1,1,1,4] j) i)
    norm_num [point,d] at eq
    linear_combination eq / 4
  have oneClass (x y : G) (nx : x ^ 2 ≠ 1) (ny : y ^ 2 ≠ 1) : IsConj (x ^ 2) (y ^ 2) := by
    apply ConjClasses.mk_eq_mk_iff_isConj.mp
    apply class_eq_of_characters
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    by_cases hi : i = 4
    · subst i
      rw [last x nx,last y ny]
    rw [point i hi,point i hi]
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) 5 (by rw [order]; decide)
  exact no_five oneClass x hx

/-- Four involutive lines and a single four-dimensional simple are
incompatible with a braiding. -/
theorem Witness.not_klein20 {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (w : Witness C .klein20) : False := by
  let sym : SymmetricCategory C :=
    { toBraidedCategory := inferInstance
      symmetry := w.symmetric_of_large (by decide) (by decide) }
  obtain ⟨H,grp,fin,z,central,square,⟨E⟩⟩ := exists_super_rep_equivalence C
  let := Fintype.ofFinite H
  let : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let : BraidedCategory (FDRep ℂ H) :=
    (Tannaka.representationSymmetry ℂ z central square).toBraidedCategory
  let e := w.e.trans (SimpleClass.equivOfEquivalence E.equiv)
  have tab : categoryTable ℂ e = (u).rule :=
    (categoryTable_of_equivalence E.equiv w.e).trans w.rule
  apply impossible e tab (w.laws.simple_labels ℂ e tab).1
  · intro i
    have t : (Module.finrank ℂ (e i).rep : ℝ) = (u).profile.dims i := by
      rw [← fusionFPDim_eq_finrank]
      let := Fintype.ofEquiv (Fin 5) e
      let := Fintype.ofEquiv (Fin 5) w.e
      rw [← categoryTable_fpDim ℂ e,tab,← w.rule,categoryTable_fpDim,w.dims]
    exact_mod_cast t
  · have t : (Nat.card H : ℝ) = (20 : ℕ) :=
      (globalFPDim ℂ H).symm.trans ((fusionGlobalFPDim_equivalence ℂ E.equiv).symm.trans w.total)
    rw [Nat.card_eq_fintype_card] at t
    exact_mod_cast t

end CatLib.RankFive.Integral
