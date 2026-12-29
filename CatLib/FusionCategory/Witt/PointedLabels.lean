/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:40:26 +08:00
-/
module

public import CatLib.Classification.Modular.Pointed.Models
public import CatLib.FusionCategory.Witt.PointedGauss
public import CatLib.FusionCategory.Witt.PointedGenerators

/-! # Witt classes of the fifteen pointed braided rows of ranks two to five

The generating lines use the orientation of the type A level-one models.
The opposite choice at five differs by the anisotropic norm plane.
On the groups of order four the central charge selects the corresponding
even multiple of the Ising generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Label
open CategoryTheory Witt Signature.Pointed WZW.Generation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "two" => (Subtype.mk 2 Nat.prime_two : Nat.Primes)
local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)
local notation "five" => (Subtype.mk 5 (by decide) : Nat.Primes)
local notation "J" => classOf Ising.model

/-- The modular graded model of a row, with its actual braiding. -/
abbrev wittModel (a : Label) : Witt.Model ℂ := metricModel a.cocycle a.cocycle_metric

/-- The corresponding class in the pseudounitary subgroup. -/
abbrev witt (a : Label) : Signature.unitary := metricClass a.cocycle a.cocycle_metric

theorem witt_presents (a : Label) : Presents a.witt.val a.rank := by
  simpa only [← Nat.card_eq_fintype_card,Shape.card,rank,witt] using
    metric_presents a.cocycle a.cocycle_metric

theorem witt_phase (a : Label) : phase a.witt = Signature.phase a.gauss := by
  rw [witt,metric_phase,gauss]
  simp_rw [← a.cocycle_self]

/-- A prime-rank row is already a completely anisotropic representative. -/
theorem anisotropic (a : Label) (p : a.rank.Prime) :
    IsCompletelyAnisotropic ℂ a.Model := by
  let := SimpleClass.fintype ℂ a.Model
  have pt : IsPointedTensorCategory (C:=a.Model) :=
    PointedTensorCategory.pointed (k:=ℂ) inferInstance
  apply anisotropic_of_squarefree (X:=a.wittModel) (integral_of_pointed ℂ pt) p.prime.squarefree
  rw [(pointed_iff_globalFPDim_eq_rank ℂ).mp pt,← Nat.card_eq_fintype_card,a.rank_model]

theorem prime_eq_iff {a b : Label} (p : a.rank.Prime) (q : b.rank.Prime) :
    a.witt = b.witt ↔ a = b := by
  refine ⟨fun e => (a.braided_iff_eq b).mp ?_,fun e => congrArg _ e⟩
  exact anisotropic_unique (X:=a.wittModel) (Y:=b.wittModel) (congrArg Subtype.val e)
    (a.anisotropic p) (b.anisotropic q)

private theorem cyclic_sum (n : ℕ) [NeZero n] :
    (∑ x : Cyclic n, (root ((x.toAdd.val * x.toAdd.val) • ((n-1:ℕ) : ZMod (2*n))) : ℂ)) =
      ∑ j : ZMod n, scalarA n j.val := by
  rw [← Equiv.sum_comp (Multiplicative.ofAdd : ZMod n ≃ Cyclic n)]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd j) = j from rfl,nsmul_eq_mul,← Nat.cast_mul,root_natCast,
    scalarA_quadratic,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (NeZero.pos n)]
  congr 1
  push_cast
  ring

private theorem eq_line {a : Label} (p : Nat.Primes) [NeZero p.val]
    (r : a.rank = p.val) (e : a.gauss = ∑ j : ZMod p.val, scalarA p.val j.val) :
    a.witt = primeLine p := by
  have h : Presents a.witt.val (p.val^1) := by rw [pow_one,← r]; exact a.witt_presents
  have t : Presents (primeLine p).val (p.val^1) := by rw [pow_one]; exact primeLine_presents p
  exact (h.pow_eq_iff p.property t).mpr ⟨⟨1,rfl⟩,by rw [a.witt_phase,line_phase,e]⟩

theorem semion : (Label.witt ⟨.cyclicTwo,0⟩) = primeLine two :=
  eq_line (a:=⟨.cyclicTwo,0⟩) two rfl (cyclic_sum 2)

theorem reverse_semion : (Label.witt ⟨.cyclicTwo,1⟩) = -primeLine two := by
  rw [← semion,← add_eq_zero_iff_eq_neg]
  let a : Label := ⟨.cyclicTwo,0⟩
  let b : Label := ⟨.cyclicTwo,1⟩
  have h : Presents (b.witt + a.witt).val ((2^1)^2) := b.witt_presents.add a.witt_presents
  apply h.primary Nat.prime_two
  rw [phase_add,witt_phase,witt_phase,← Signature.phase_mul,mul_comm,gauss_semion_mul]
  simpa using Signature.phase_pos (show (0:ℝ) < 2 by norm_num)

theorem cyclicThree_zero : (Label.witt ⟨.cyclicThree,0⟩) = primeLine three :=
  eq_line (a:=⟨.cyclicThree,0⟩) three rfl (cyclic_sum 3)

theorem cyclicFive_one : (Label.witt ⟨.cyclicFive,1⟩) = primeLine five :=
  eq_line (a:=⟨.cyclicFive,1⟩) five rfl (cyclic_sum 5)

private theorem other_line {a b : Label} (p : Nat.Primes) (o : Odd p.val)
    (h : a.rank = p.val) (g : b.rank = p.val) (ne : a ≠ b) :
    a.witt = b.witt + primary p := by
  have s : Presents (a.witt - b.witt).val ((p.val^1)^2) := by
    rw [pow_one,sq,sub_eq_add_neg]
    exact (h ▸ a.witt_presents).add (g ▸ b.witt_presents).neg
  have u : phase (a.witt - b.witt) ^ 2 = 1 := s.odd (by rwa [pow_one])
  have d : a.witt - b.witt ≠ 0 := fun e =>
    ne ((prime_eq_iff (h ▸ p.property) (g ▸ p.property)).mp (sub_eq_zero.mp e))
  rw [add_comm,← sub_eq_iff_eq_add]
  exact ((primary_alternative s p.property u).resolve_left d).unique (atom p)

theorem cyclicThree_one :
    (Label.witt ⟨.cyclicThree,1⟩).val = -(primeLine three).val := by
  have e := other_line (a:=⟨.cyclicThree,1⟩) (b:=⟨.cyclicThree,0⟩) three
    (by decide) rfl rfl (by decide)
  rw [e,cyclicThree_zero,AddSubgroup.coe_add,eq_neg_iff_add_eq_zero,
    add_right_comm,← two_smul ℕ,primeLine_double_three three (by decide),← two_smul ℕ]
  exact (addOrderOf_eq_prime_iff.mp (primary_order three)).1

theorem cyclicFive_zero :
    (Label.witt ⟨.cyclicFive,0⟩) = primeLine five + primary five := by
  rw [← cyclicFive_one]
  exact other_line (a:=⟨.cyclicFive,0⟩) (b:=⟨.cyclicFive,1⟩) five (by decide) rfl rfl (by decide)

/-- Eighth-root indices for the square-rank rows. -/
def fourIndex : Label → ℕ
  | ⟨.cyclicFour,i⟩ => 2*i.val + 1
  | ⟨.kleinFour,i⟩ => kleinIndex i
  | _ => 0

theorem fourIndex_lt (a : Label) : a.fourIndex < 8 := by revert a; decide +kernel

theorem four_class {a : Label} (r : a.rank = 4) :
    a.witt.val = (2*a.fourIndex) • (J) := by
  have s : a.gauss = 2 * (Ising.ζ^2)^a.fourIndex := by
    obtain ⟨t,i⟩ := a
    cases t
    · simp [rank,Shape.rank] at r
    · simp [rank,Shape.rank] at r
    · exact gauss_cyclicFour i
    · exact gauss_kleinFour i
    · simp [rank,Shape.rank] at r
  have e : a.witt = a.fourIndex • Signature.isingSquare := by
    apply match_square (m:=1) (n:=a.fourIndex) Nat.prime_two
    · rw [show (2^1)^2 = 4 by rfl,← r]
      exact a.witt_presents
    · rw [← pow_mul,mul_comm,pow_mul]
      exact Signature.square_presents.nsmul _
    have u : Signature.phase 2 = 1 := by
      simpa using Signature.phase_pos (show (0:ℝ) < 2 by norm_num)
    rw [witt_phase,s,Signature.phase_mul,u,one_mul,phase_smul,Signature.phase_isingSquare]
    exact Signature.phase_torsion (Ising.ζ_primitive.isOfFinOrder (by decide)).pow.pow
  rw [e,mul_comm 2,mul_smul]
  rfl

end CatLib.LowRankPointed.Label
