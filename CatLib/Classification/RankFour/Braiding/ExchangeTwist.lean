/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:05:34 +08:00
-/
module

public import CatLib.Classification.RankFour.Braiding.Exchange
public import CatLib.FusionCategory.Fermionic.Premodular
public import CatLib.FusionCategory.Dimension.ExponentPrimes
public import CatLib.Modular.PositiveTwist

/-!
# The transparent involution and the twists on its nontrivial orbit

Orthogonality with the dimension row and the free involution give
`S₂₂ = -1`. Balancing forces the transparent involution to have twist
minus one. Consequently the two exchanged objects cannot be dual.
-/

@[expose] public section
namespace CatLib.RankFour.Model.Exchange
open CategoryTheory FusionCenter QuarticPrimitive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
open scoped Classical

variable {m : Model} {p : ℕ} (E : Exchange m p)
    {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (e : Fin 4 ≃ SimpleClass C) (h : categoryTable ℂ e = m.table)
    (r : RibbonStructure C) (hr : PositiveRibbon r)
local notation "Z" => centralizerClasses ℂ (⊤ : ObjectProperty C)
local notation "S" => r.sMatrix ℂ
local notation "D" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r
include E h hr

private lemma ribbon_dims :
    D (e 0) = 1 ∧ D (e 1) = 1 ∧ D (e 2) = (dim e 2 : ℂ) ∧ D (e 3) = (dim e 2 : ℂ) := by
  obtain ⟨u,x,yz,_⟩ := E.dims e h
  have q (i : Fin 4) : D (e i) = (dim e i : ℂ) := hr (e i)
  simp only [q,u,x,yz,Complex.ofReal_one,and_self]

private lemma unit_columns :
    S (e 0) (e 2) = (dim e 2 : ℂ) ∧ S (e 1) (e 2) = (dim e 2 : ℂ) ∧
    S (e 1) (e 1) = 1 := by
  obtain ⟨u,x,y,_⟩ := E.ribbon_dims e h r hr
  have one : (Z).mem (e 0) := by rw [(m.table_laws.simple_labels ℂ e h).1]; exact (Z).unit
  have cen := (E.center e h).1
  have link (i j : Fin 4) (hi : (Z).mem (e i)) :
      S (e i) (e j) = D (e i) * D (e j) := r.sMatrix_of_centralizes ℂ _ _ (hi _ trivial)
  rw [link 0 2 one,link 1 2 cen,link 1 1 cen,u,x,y,one_mul,one_mul]
  exact ⟨rfl,rfl,rfl⟩

lemma diagonal : S (e 2) (e 2) = -1 := by
  let := Fintype.ofEquiv _ e
  obtain ⟨u,x,y,z⟩ := E.ribbon_dims e h r hr
  obtain ⟨s0,s1,_⟩ := E.unit_columns e h r hr
  have ne : (dim e 2 : ℂ) ≠ 0 := by exact_mod_cast ((dim_character e).positive 2).ne'
  have prod := sMatrix_product r (e 2) (e 1) (e 2)
  rw [← e.sum_comp,Fin.sum_univ_four] at prod
  have mul (j : Fin 4) : fusionMultiplicity ℂ (e 1).rep (e 2).rep (e j).rep =
      ![0,0,0,1] j := by
    change categoryTable ℂ e 1 2 j = _
    rw [h,E.exchange]
  simp only [mul,Matrix.cons_val, Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,one_mul,
    y,s1] at prod
  have pair : S (e 3) (e 2) = S (e 2) (e 2) := by
    apply mul_right_cancel₀ ne
    rw [←prod,mul_comm]
  have outside : ¬ ∀ Y, Centralizes (e 2).rep Y := by
    intro all
    exact (E.center e h).2 (fun Y _ => all Y)
  have weighted := Fermionic.weighted r (e 2)
  rw [ite_eq_right outside,← e.sum_comp,Fin.sum_univ_four,
    sMatrix_swap r (e 2) (e 0),sMatrix_swap r (e 2) (e 1),sMatrix_swap r (e 2) (e 3),
    s0,s1,pair,u,x,y,z] at weighted
  apply mul_right_cancel₀ ne
  linear_combination weighted / 2

private lemma involution_twist :
    t (e 1) ^ 2 = 1 ∧ t (e 1) * t (e 2) = t (e 3) := by
  let := Fintype.ofEquiv _ e
  obtain ⟨u,_,_,z⟩ := E.ribbon_dims e h r hr
  obtain ⟨_,s1,sx⟩ := E.unit_columns e h r hr
  have one : t (e 0) = 1 := by rw [(m.table_laws.simple_labels ℂ e h).1, twistScalar_vacuum]
  have bal (i : Fin 4) : t (e 1) * t (e i) * S (e 1) (e i) =
      ∑ j, (m.table 1 i j : ℂ) * t (e j) * D (e j) := by
    rw [sMatrix_balancing_sum,← e.sum_comp,← h]
    simp only [categoryTable,ribbonTrace_id_eq_ribbonSimpleDimension]
  constructor
  · simpa only [E.involution,Fin.sum_univ_four,Matrix.cons_val,sx,one,u, Nat.cast_zero,
      Nat.cast_one,one_mul,mul_one,zero_mul,add_zero,pow_two] using bal 1
  · apply mul_right_cancel₀ (show (dim e 2 : ℂ) ≠ 0 by exact_mod_cast ((dim_character e).positive 2).ne')
    simpa only [E.exchange,Fin.sum_univ_four,Matrix.cons_val,s1,z,Nat.cast_zero,
      Nat.cast_one,one_mul,zero_mul,zero_add] using bal 2

private lemma square_balance :
    (m.table 2 2 = ![1,0,p,p] →
      -(t (e 2) ^ 2) = 1 + (p:ℂ) * (t (e 2) + t (e 3)) * (dim e 2 : ℂ)) ∧
    (m.table 2 2 = ![0,1,p,p] →
      -(t (e 2) ^ 2) = t (e 1) + (p:ℂ) * (t (e 2) + t (e 3)) * (dim e 2 : ℂ)) := by
  let := Fintype.ofEquiv _ e
  obtain ⟨u,x,y,z⟩ := E.ribbon_dims e h r hr
  have one : t (e 0) = 1 := by rw [(m.table_laws.simple_labels ℂ e h).1, twistScalar_vacuum]
  have bal : t (e 2) ^ 2 * S (e 2) (e 2) =
      ∑ j, (m.table 2 2 j : ℂ) * t (e j) * D (e j) := by
    rw [pow_two,sMatrix_balancing_sum,← e.sum_comp,← h]
    simp only [categoryTable,ribbonTrace_id_eq_ribbonSimpleDimension]
  rw [Fin.sum_univ_four,E.diagonal e h r hr,u,x,y,z,one] at bal
  constructor <;> intro g <;> simp only [g,Matrix.cons_val,Nat.cast_zero,Nat.cast_one] at bal <;>
    linear_combination bal

/-- The transparent involution has twist minus one. -/
lemma fermion : t (e 1) = -1 := by
  let := Fintype.ofEquiv _ e
  obtain ⟨sq,swap⟩ := E.involution_twist e h r hr
  apply (sq_eq_one_iff.mp sq).resolve_left
  intro boson
  rw [boson,one_mul] at swap
  have eq : (2:ℂ) * p * t (e 2) * (dim e 2 : ℂ) = -(t (e 2) ^ 2) - 1 := by
    obtain ⟨a,b⟩ := E.square_balance e h r hr
    rcases E.square with g|g
    · have w := a g
      rw [←swap] at w
      linear_combination -w
    · have w := b g
      rw [←swap,boson] at w
      linear_combination -w
  have small := (congrArg Norm.norm eq).trans_le (norm_sub_le _ _)
  have dimpos := (dim_character e).positive 2
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos dimpos,norm_neg,norm_pow,
    ribbonTwist_norm_one,norm_one] at small
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast E.pos
  have hd := (E.dim_bounds e h).1
  nlinarith only [hp,hd,small,mul_le_mul_of_nonneg_right hp dimpos.le]

lemma opposite_twists : t (e 3) = -t (e 2) := by
  rw [← (E.involution_twist e h r hr).2,E.fermion e h r hr,neg_one_mul]

/-- Duality cannot exchange these labels, since their twists are opposite. -/
lemma not_dual_pair : m.dual 2 ≠ 3 := by
  intro pair
  have dual := (m.table_laws.simple_labels ℂ e h).2 2
  rw [pair] at dual
  have neg := E.opposite_twists e h r hr
  rw [dual,ribbonTwist_dual] at neg
  exact (Vafa.twistUnit ℂ r (e 2)).ne_zero (by
    change t (e 2) = 0
    linear_combination neg / 2)

/-- With the vacuum in the square, the two noninvertibles have
opposite primitive fourth roots of unity as twists. -/
lemma twist_square (sq : m.table 2 2 = ![1,0,p,p]) : t (e 2) ^ 2 = -1 := by
  have eq := (E.square_balance e h r hr).1 sq
  rw [E.opposite_twists e h r hr,add_neg_cancel,mul_zero,zero_mul,add_zero] at eq
  linear_combination -eq

end CatLib.RankFour.Model.Exchange
