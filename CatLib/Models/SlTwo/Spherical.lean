/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:45:17 +08:00
-/
module

public import CatLib.Models.SlTwo.BracketParameter
public import CatLib.FusionCategory.Sphericalization.SignedAssociativity

/-!
# Spherical structures for all complex realizations of the sl₂ fusion table

In the sphericalization every edge of the fundamental fusion graph has
coefficient `±1`. The graph is a path, so changing the sign of each lift
by the product along the path from the vacuum makes every edge positive.
Associativity forces the remaining rows one at a time. Consequently the
spherical cover has a section.
-/

@[expose] public section
namespace CatLib.SlTwo
open CategoryTheory MonoidalCategory SelfDualSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

private theorem rows_of_fundamental (hk : 1 ≤ k)
    (s : Weight k → Weight k → Weight k → ℤ)
    (unit : ∀ i j, s 0 i j = table k 0 i j)
    (fund : ∀ i j, s ⟨1,by omega⟩ i j = table k ⟨1,by omega⟩ i j)
    (assoc : ∀ a b c d, ∑ h, s a b h * s h c d = ∑ h, s b c h * s a h d)
    (i j l : Weight k) : s i j l = table k i j l := by
  let x : Weight k := ⟨1,by omega⟩
  have base (a b c d : Weight k) :
      ∑ h, (table k a b h : ℤ) * table k h c d =
        ∑ h, (table k b c h : ℤ) * table k a h d := by
    exact_mod_cast (table_laws k).assoc a b c d
  induction i using WellFounded.induction (measure (fun i : Weight k => i.val)).wf generalizing j l with
  | h i ih =>
    cases i using Fin.cases with
    | zero => exact unit j l
    | succ i =>
      have prev := ih i.castSucc (show i.castSucc.val < i.succ.val by simp)

      have diff :
          ∑ h, (table k x i.castSucc h : ℤ) *
            (s h j l - table k h j l) = 0 := by
        simp only [mul_sub,Finset.sum_sub_distrib]
        rw [base]
        have a := assoc x i.castSucc j l
        simp only [x,fund,prev] at a
        exact sub_eq_zero.mpr a
      rw [Finset.sum_eq_single i.succ] at diff
      · have up : table k x i.castSucc i.succ = 1 := by
          rw [fundamental_rule hk]
          simp; omega
        rw [up,Nat.cast_one,one_mul] at diff
        exact sub_eq_zero.mp diff
      · intro h _ hh
        rw [fundamental_rule hk]
        have ne : i.castSucc.val + 1 ≠ h.val := fun e => hh (Fin.ext e.symm)
        rw [ite_eq_right ne,add_zero]
        split
        · rename_i he
          have low : ∀ z : Weight k, z.val < i.castSucc.val → s z j l = table k z j l := by
            intro z hz
            exact ih z (show z.val < i.succ.val by simp at hz ⊢; omega) j l
          rw [low h (by omega),sub_self,mul_zero]
        · simp
      · simp

private theorem edge_signs (hk : 1 ≤ k) (a : Weight k → Weight k → ℤ)
    (symm : ∀ i j, a i j = a j i)
    (unit : a 0 ⟨1,by omega⟩ = 1)
    (bounds : ∀ i j, |a i j| ≤ table k ⟨1,by omega⟩ i j ∧
      a i j ≡ (table k ⟨1,by omega⟩ i j : ℤ) [ZMOD 2]) :
    ∃ p : Weight k → ℤ, p 0 = 1 ∧ p ⟨1,by omega⟩ = 1 ∧ (∀ i, p i ^ 2 = 1) ∧
      ∀ i j, p i * p j * a i j = table k ⟨1,by omega⟩ i j := by
  let edge (n : ℕ) : ℤ := if h : n < k then a ⟨n,by omega⟩ ⟨n+1,by omega⟩ else 0
  let p (i : Weight k) := ∏ n ∈ Finset.range i.val, edge n
  have val (i j : Weight k) (h : i.val + 1 = j.val) : edge i.val = a i j := by
    unfold edge
    rw [dite_eq_left (by omega)]
    congr 1
    exact Fin.ext h
  have sqEdge (i j : Weight k) (h : i.val + 1 = j.val) : a i j ^ 2 = 1 := by
    have b := bounds i j
    simp only [fundamental_rule hk,ite_eq_left h,ite_eq_right (show j.val+1 ≠ i.val by omega),
      zero_add,Nat.cast_one,Int.modEq_iff_dvd,abs_le] at b
    have : a i j = 1 ∨ a i j = -1 := by omega
    rcases this with hp | hp <;> rw [hp] <;> norm_num
  have square (i : Weight k) : p i ^ 2 = 1 := by
    unfold p; rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro n hn
    rw [Finset.mem_range] at hn
    let u : Weight k := ⟨n,by omega⟩
    let v : Weight k := ⟨n+1,by omega⟩
    exact (congrArg (· ^ 2) (val u v rfl)).trans (sqEdge u v rfl)
  have pos (i j : Weight k) (h : i.val + 1 = j.val) : p i * p j * a i j = 1 := by
    have e : p j = p i * a i j := by unfold p; rw [← h,Finset.prod_range_succ,val i j h]
    rw [e,show p i * (p i * a i j) * a i j = p i ^ 2 * a i j ^ 2 by ring,
      square,sqEdge i j h,one_mul]
  refine ⟨p,by simp [p],?_,square,?_⟩
  · simpa [p] using (val 0 ⟨1,by omega⟩ rfl).trans unit
  · intro i j
    have b := (bounds i j).1
    rw [fundamental_rule hk] at b ⊢
    by_cases h : j.val + 1 = i.val
    · rw [mul_comm (p i),symm,pos j i h,ite_eq_left h,ite_eq_right (show i.val + 1 ≠ j.val by omega)]
      norm_num
    rw [ite_eq_right h,zero_add] at b ⊢
    by_cases g : i.val + 1 = j.val
    · rw [pos i j g,ite_eq_left g]; norm_num
    rw [ite_eq_right g] at b ⊢
    have hz : a i j = 0 := by simpa using b
    simp [hz]

private theorem resign_assoc (s : Weight k → Weight k → Weight k → ℤ)
    (assoc : ∀ a b c d, ∑ h, s a b h * s h c d = ∑ h, s b c h * s a h d)
    (p : Weight k → ℤ) (hp : ∀ i, p i ^ 2 = 1) (a b c d : Weight k) :
    let t := fun i j l => (p i * p j * p l) * s i j l
    ∑ h, t a b h * t h c d = ∑ h, t b c h * t a h d := by
  let m := p a * p b * p c * p d
  calc
    _ = m * ∑ h, s a b h * s h c d := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by
        dsimp only [m]
        linear_combination p a * p b * p c * p d * s a b h * s h c d * hp h
    _ = m * ∑ h, s b c h * s a h d := by rw [assoc]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by
        dsimp only [m]
        linear_combination -(p a * p b * p c * p d * s b c h * s a h d) * hp h

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  (e : Weight k ≃ SimpleClass C) (ht : categoryTable ℂ e = table k)

include ht

theorem vacuum_label : e 0 = fusionUnitClass ℂ := by
  let := SimpleClass.fintype ℂ C
  have right := (categoryTable_laws ℂ e).rightUnit 0 0
  rw [ht,(table_laws k).leftUnit] at right
  have h : e.symm (fusionUnitClass ℂ) = 0 := by
    by_contra ne
    simp [ne] at right
  exact (congrArg e h.symm).trans (e.apply_symm_apply _)

theorem dual_label (i : Weight k) : fusionDualClass ℂ (e i) = e i := by
  let := SimpleClass.fintype ℂ C
  have h := fusionMultiplicity_unit ℂ (e i) (e i)
  rw [← vacuum_label e ht] at h
  change (categoryTable ℂ e i i 0 : ℤ) = _ at h
  simp [ht,table] at h
  exact h.symm

theorem selfDual_of_table : SelfDualSimples C := by
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨eqToIso (congrArg SimpleClass.rep (dual_label e ht j).symm) ≪≫
    fusionDualClassRepIso ℂ (e j)⟩

/-- Every complex realization of the sl₂ fusion table admits a spherical structure. -/
theorem spherical_of_table : AdmitsSphericalStructure C := by
  let := SimpleClass.fintype ℂ C
  let sd := selfDual_of_table e ht
  let s (i j l : Weight k) := signedCoefficient sd (e i) (e j) (e l)
  have unit (i j : Weight k) : s 0 i j = if i = j then 1 else 0 := by
    simp [s,vacuum_label e ht,signedCoefficient_swap_outer sd (fusionUnitClass ℂ),
      signedCoefficient_unit,eq_comm]
  by_cases hk : 1 ≤ k
  swap
  · have zero (i : Weight k) : i = 0 := Fin.ext (by simp; omega)
    apply spherical_of_resigned sd (fun _ => false)
    intro i j l
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    obtain ⟨c,rfl⟩ := e.surjective l
    change _ * s a b c = (categoryTable ℂ e a b c : ℤ)
    rw [zero a,unit,ht]
    simp [signInt,table]
  let x : Weight k := ⟨1,by omega⟩
  obtain ⟨p,p₀,p₁,psq,pos⟩ := edge_signs hk (s x)
    (fun i j => signedCoefficient_swap_last sd _ _ _) (by
      rw [show s x 0 x = s x x 0 from signedCoefficient_swap_last sd _ _ _]
      simp [s,vacuum_label e ht,signedCoefficient_unit]) (by
      intro i j
      rw [← ht]
      exact signedCoefficient_bounds sd _ _ _)
  have assoc (a b c d : Weight k) :
      ∑ h, s a b h * s h c d = ∑ h, s b c h * s a h d := by
    have h := signedCoefficient_assoc sd (e a) (e b) (e c) (e d)
    rw [← e.sum_comp, ← e.sum_comp (fun i =>
      signedCoefficient sd (e b) (e c) i * signedCoefficient sd (e a) i (e d))] at h
    exact h
  let t := fun i j l => (p i * p j * p l) * s i j l
  have zero (i j) : t 0 i j = table k 0 i j := by
    by_cases hij : i = j
    · subst j
      simp [t,p₀,unit,table,← sq,psq]
    · simp [t,unit,table,hij]
  have one (i j) : t x i j = table k x i j := by
    simpa only [t,x,p₁,one_mul] using pos i j
  let b (i : SimpleClass C) := decide (p (e.symm i) = -1)
  have sign (i : Weight k) : signInt (b (e i)) = p i := by
    rcases sq_eq_one_iff.mp (psq i) with h|h <;> norm_num [b,signInt,h]
  apply spherical_of_resigned sd b
  intro i j l
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  obtain ⟨c,rfl⟩ := e.surjective l
  rw [sign,sign,sign]
  change t a b c = (categoryTable ℂ e a b c : ℤ)
  rw [ht]
  exact rows_of_fundamental hk t zero one (resign_assoc s assoc p psq) a b c

end CatLib.SlTwo
