/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:33:08 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Schur

/-! # Conjugacy of generators from a common primitive eigenvalue -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {G k : Type} [Group G] [Field k]
local notation "V" => Untwisted k G
local notation "Z" => Center (Untwisted k G)
local notation "h₀" => trivialTwist k G

open Finset
variable [Fintype G] {R : Subgroup G} [R.Normal] {X : Center (Untwisted k G)}
  {a b : G} {t : k}

theorem Weight.power_sums (w : Weight X a t) (ha : a ∈ R)
    (ht : IsPrimitiveRoot t (Nat.card R)) (hb : b ∈ R) :
    ∃ u : G → k, (∀ g, u g ^ Nat.card R = 1) ∧ (∀ g, u g = t ↔ g*b*g⁻¹ = a) ∧
      ∀ i : ℕ, ∀ c : k, (∀ v, c • v = ∑ g : G, returnMap X (g*b^i*g⁻¹) v) →
        c = ∑ g : G, u g ^ i := by
  have m := w.generates ha ht
  obtain ⟨v,nv,ev⟩ := w
  have orda : orderOf a = Nat.card R := by rw [← Nat.card_zpowers,m]
  have p (g : G) : ∃ i : ℕ, i < Nat.card R ∧ a^i = g*b*g⁻¹ := by
    have d : g*b*g⁻¹ ∈ Subgroup.zpowers a := by rw [m]; exact Subgroup.Normal.conj_mem ‹_› _ hb _
    obtain ⟨i,hi,e⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp d)
    exact ⟨i,orda ▸ mem_range.mp hi,e⟩
  choose f lt hf using p
  refine ⟨fun g => t ^ f g,fun g => ?_,fun g => ?_,?_⟩
  · rw [pow_right_comm,ht.pow_eq_one,one_pow]
  · rw [← hf]
    have inj (i j : ℕ) (e : t^i = t^j) : a^i = a^j := by
      rw [← pow_mod_orderOf t,← pow_mod_orderOf t j,← ht.eq_orderOf] at e
      rw [← pow_mod_orderOf a,← pow_mod_orderOf a j,orda,
        ht.pow_inj (Nat.mod_lt i Nat.card_pos) (Nat.mod_lt j Nat.card_pos) e]
    constructor
    · intro h
      exact (inj _ 1 (h.trans (pow_one _).symm)).trans (pow_one _)
    · intro h
      exact smul_left_injective k nv
        ((return_pow ev _).symm.trans (by rw [h,ev]))
  intro i c hc
  apply smul_left_injective k nv
  dsimp only
  rw [hc,sum_smul]
  refine sum_congr rfl fun g _ => ?_
  rw [show g*b^i*g⁻¹ = (g*b*g⁻¹)^i from (map_pow (MulAut.conj g) b i),← hf]
  exact return_pow (return_pow ev _) _

omit [Group G] in
theorem extract {n : ℕ} (hn : n ≠ 0) (ht : IsPrimitiveRoot t n) (u : G → k)
    (root : ∀ g, u g ^ n = 1) :
    (∑ i ∈ range n, (∑ g, u g ^ i) / t^i) =
      ((univ.filter fun g => u g = t).card : k) * n := by
  simp only [sum_div]
  rw [sum_comm,← nsmul_eq_mul,← sum_const, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  split
  · rename_i e
    simp [e,ht.ne_zero hn]
  rename_i ne
  simp_rw [← div_pow]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (show u g / t ≠ 1 from
    fun e => ne ((div_eq_one_iff_eq (ht.ne_zero hn)).mp e)))
  rw [geom_sum_mul,div_pow,root,ht.pow_eq_one,div_one,sub_self,zero_mul]

/-- In an irreducible representation, two elements of a normal subgroup
of order n with a common primitive n-th eigenvalue are conjugate in G. -/
theorem Weight.conjugate [IsAlgClosed k] [CharZero k] [Simple X] (x : Weight X a t)
    (y : Weight X b t) (ha : a ∈ R) (hb : b ∈ R) (ht : IsPrimitiveRoot t (Nat.card R)) :
    IsConj b a := by
  obtain ⟨u,hu,eu,cu⟩ := x.power_sums ha ht hb
  obtain ⟨v,hv,ev,cv⟩ := y.power_sums hb ht hb
  have eq (i : ℕ) : ∑ g, u g ^ i = ∑ g, v g ^ i := by
    obtain ⟨c,hc⟩ := class_sum_scalar (X := X) (b^i)
    exact (cu i c hc).symm.trans (cv i c hc)
  have d := extract Nat.card_pos.ne' ht u hu
  simp_rw [eq] at d
  rw [extract Nat.card_pos.ne' ht v hv] at d
  have nz : (univ.filter fun g => v g = t).card ≠ 0 :=
    (card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,(ev 1).mpr (by simp)⟩⟩).ne'
  have pos : (univ.filter fun g => u g = t).card ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at d
    exact mul_ne_zero (Nat.cast_ne_zero.mpr nz) (Nat.cast_ne_zero.mpr Nat.card_pos.ne') d
  obtain ⟨g,e⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
  exact isConj_iff.mpr ⟨g,(eu g).mp (mem_filter.mp e).2⟩

end CatLib.TwistedGradedVec