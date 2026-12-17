/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:45:11 +08:00
-/
module

public import CatLib.Classification.RankTwo.ClosedSquare
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Dimension.PositiveCharacter

/-! # Proper fusion subrings in the quartic dimension field

Linear independence of the simple dimensions excludes both a singleton
complement and a nonunit invertible. A proper subring with a nonunit is
therefore Fibonacci. Its action on the other two simples fixes their order.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuarticPrimitive
open CategoryTheory SelfDualSphericalization Matrix
open scoped Classical Matrix
set_option backward.isDefEq.respectTransparency false

private theorem fibonacci_action {a b c : ℕ} (xx : 1+a=a*a+b*b)
    (yy : 1+c=b*b+c*c) (xy : b=a*b+b*c) :
    (a=0 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=0) := by
  have small {u v : ℕ} (eq : 1+u=u*u+v*v) : u≤1 := by
    by_contra! bad
    nlinarith only [eq,Nat.mul_le_mul_left u bad,Nat.zero_le (v*v),bad]
  have ha := small xx
  have hc := small (v:=b) (u:=c) (by omega)
  have hb : b≤1 := by
    by_contra! bad
    nlinarith only [xx,Nat.mul_le_mul_left b bad,Nat.zero_le (a*a),ha,bad]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

private theorem outside_fibonacci {t : FusionTable 4} (h : t.Laws 0 id)
    (sq : ∀ k, t 1 1 k=(![1,1,0,0] : Fin 4 → ℕ) k) :
    (t 1 2 2=0 ∧ t 1 2 3=1 ∧ t 1 3 3=1) ∨ (t 1 2 2=1 ∧ t 1 2 3=1 ∧ t 1 3 3=0) := by
  have u (j k) := h.leftUnit j k
  have z (j) := h.coeff_unit 1 j
  have r (j) : t 1 j 1=t 1 1 j := h.reciprocity 1 j 1
  have swap : t 1 3 2=t 1 2 3 := h.reciprocity 1 3 2
  apply fibonacci_action
  · simpa [Fin.sum_univ_four,sq,u,z,r,swap] using h.assoc 1 1 2 2
  · simpa [Fin.sum_univ_four,sq,u,z,r,swap] using h.assoc 1 1 3 3
  · simpa [Fin.sum_univ_four,sq,u,z,r,swap,mul_comm (t 1 3 3)] using h.assoc 1 1 2 3

private theorem labels : ∀ A : Finset (Fin 4), 0∈A → (∃ j∈A,j≠0) → A≠Finset.univ →
    ∃ π : Equiv.Perm (Fin 4), π 0=0 ∧ (A={π 0,π 1} ∨ A={π 0,π 1,π 2}) := by
  decide +kernel

/-- The products f² = 1 + f, fx = y and x² = 1 + ax + by in a numbering
whose first two labels are exactly the given proper closed subset. -/
theorem fibonacci_subring_of_closed {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ind : LinearIndependent ℚ (fun i => (fusionFPDim ℂ (e i).rep:ℂ)))
    (A : Finset (Fin 4)) (unit : 0∈A) (nonunit : ∃ j∈A,j≠0) (proper : A≠Finset.univ)
    (closed : ∀ i∈A, ∀ j∈A, ∀ k, 0<categoryTable ℂ e i j k → k∈A) :
    ∃ π : Equiv.Perm (Fin 4), π 0=0 ∧ A={0,π 1} ∧
      (∀ k, categoryTable ℂ e (π 1) (π 1) (π k)=(![1,1,0,0] : Fin 4 → ℕ) k) ∧
      (∀ k, categoryTable ℂ e (π 1) (π 2) (π k)=(![0,0,0,1] : Fin 4 → ℕ) k) ∧
      ∃ a b : ℕ, ∀ k, categoryTable ℂ e (π 2) (π 2) (π k)=(![1,0,a,b] : Fin 4 → ℕ) k := by
  obtain ⟨π,p0,shape⟩ := labels A unit nonunit proper
  let E := π.trans e
  let t := categoryTable ℂ E
  have un : E 0=fusionUnitClass ℂ := by simpa [E,p0] using hu
  have dual (i) : fusionDualClass ℂ (E i)=E i := by
    let := simple_rightDual ℂ (E i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (E i)))).symm
  have laws : t.Laws 0 id := by simpa [t,←un,dual,Function.id_def] using categoryTable_laws ℂ E
  have cut (i j k) (hi : π i∈A) (hj : π j∈A) (hk : π k∉A) : t i j k=0 := by
    by_contra! pos
    exact hk (closed _ hi _ hj _ (Nat.pos_of_ne_zero pos))
  let d (i : Fin 4) := fusionFPDim ℂ (E i).rep
  obtain ⟨d',ch⟩ := laws.exists_dimensionCharacter
  have dc : t.DimensionCharacter d := by
    have eq : d'=d := funext fun i => (ch.fpDim_eq i).symm.trans (categoryTable_fpDim ℂ E i)
    exact eq ▸ ch
  have zeroDim : d 0=1 := by
    apply mul_right_cancel₀ (dc.positive 0).ne'
    simpa [laws.leftUnit] using dc.map_mul 0 0
  have irrational (n : ℕ) : d 1≠(n:ℝ) := by
    intro eq
    have li : LinearIndependent ℚ (fun i => (d i:ℂ)) := ind.comp π π.injective
    let c : Fin 4 → ℚ := ![-(n:ℚ),1,0,0]
    have dep : ∑ i,c i • (d i:ℂ)=0 := by
      simp [c,Fin.sum_univ_four,zeroDim,eq,Algebra.smul_def]
    have := Fintype.linearIndependent_iff.mp li c dep 1
    norm_num [c] at this
  rcases shape with pair|triple
  · have inside (i) : π i∈A ↔ i=0 ∨ i=1 := by simp [pair]
    have zero (k) (h0 : k≠0) (h1 : k≠1) : t 1 1 k=0 :=
      cut 1 1 k ((inside 1).mpr (Or.inr rfl)) ((inside 1).mpr (Or.inr rfl))
        (fun mem => ((inside k).mp mem).elim h0 h1)
    have u : t 1 1 0=1 := by simp [laws.coeff_unit]
    have bound := RankTwo.closed_square_multiplicity_le_one E un (by decide : (1:Fin 4)≠0) u zero
    change t 1 1 1≤1 at bound
    have one : t 1 1 1=1 := by
      by_contra h
      have n : t 1 1 1=0 := by omega
      have eq := dc.map_mul 1 1
      simp [Fin.sum_univ_four,u,n,zero 2 (by decide) (by decide),zero 3 (by decide) (by decide),zeroDim] at eq
      exact irrational 1 (by norm_num; nlinarith [dc.positive 1])
    have sq (k) : t 1 1 k=(![1,1,0,0] : Fin 4 → ℕ) k := by
      fin_cases k <;> first | exact u | exact one | exact zero _ (by decide) (by decide)
    have shape := outside_fibonacci laws sq
    have unitPair (i j) : t i j 0=if i=j then 1 else 0 := laws.coeff_unit i j
    have symm (i j k) : t i j k=t i k j := laws.reciprocity i j k
    have x2 : t 2 2 1=t 1 2 2 := laws.coeff_cyclic 2 2 1 |>.trans (laws.dual_mul 2 1 2)
    have y2 : t 3 3 1=t 1 3 3 := laws.coeff_cyclic 3 3 1 |>.trans (laws.dual_mul 3 1 3)
    have fx1 : t 1 2 1=0 := (symm 1 2 1).trans (sq 2)
    have fy1 : t 1 3 1=0 := (symm 1 3 1).trans (sq 3)
    rcases shape with ⟨x,c,_⟩|⟨_,c,y⟩
    · refine ⟨π,p0,by simpa only [p0] using pair,sq,?_,t 2 2 2,t 2 2 3,?_⟩
      · change ∀ k,t 1 2 k=_
        intro k; fin_cases k <;> simp [unitPair,fx1,x,c]
      · change ∀ k,t 2 2 k=_
        intro k; fin_cases k <;> simp [unitPair,x2,x]
    · let swap := Equiv.swap (2:Fin 4) 3
      have s0 : swap 0=0 := by decide +revert
      have s1 : swap 1=1 := by decide +revert
      have s2 : swap 2=3 := Equiv.swap_apply_left ..
      have s3 : swap 3=2 := Equiv.swap_apply_right ..
      have yc : t 1 3 2=1 := (symm 1 3 2).trans c
      refine ⟨swap.trans π,by simpa only [Equiv.trans_apply,s0] using p0,
        by simpa only [p0,Equiv.trans_apply,s1] using pair,?_,?_,t 3 3 3,t 3 3 2,?_⟩
      · change ∀ k,t (swap 1) (swap 1) (swap k)=_
        intro k; fin_cases k <;> simp [s0,s1,s2,s3,sq]
      · change ∀ k,t (swap 1) (swap 2) (swap k)=_
        intro k; fin_cases k <;> simp [s0,s1,s2,s3,unitPair,fy1,y,yc]
      · change ∀ k,t (swap 2) (swap 2) (swap k)=_
        intro k; fin_cases k <;> simp [s0,s1,s2,s3,unitPair,y2,y]
  · have inside (i) : π i∈A ↔ i=0 ∨ i=1 ∨ i=2 := by simp [triple]
    have outside : π 3∉A := by rw [inside];decide
    have van (k) (hk : k≠3) : t 1 3 k=0 := by
      rw [laws.reciprocity 1 3 k]
      apply cut 1 k 3 ((inside 1).mpr (Or.inr (Or.inl rfl))) _ outside
      rw [inside];fin_cases k <;> simp_all
    have eq := dc.map_mul 1 3
    simp only [Fin.sum_univ_four,van 0 (by decide),van 1 (by decide),van 2 (by decide),Nat.cast_zero,zero_mul,zero_add] at eq
    exact (irrational (t 1 3 3) (mul_right_cancel₀ (dc.positive 3).ne' eq)).elim

end CatLib.RankFour.QuarticPrimitive
