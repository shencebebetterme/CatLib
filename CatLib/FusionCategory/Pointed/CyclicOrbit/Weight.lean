/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:30:16 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Link

/-! # Primitive weights detect generators of cyclic flux groups -/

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

variable {X : Center (Untwisted k G)} {a b : G} {s t : k} {R : Subgroup G}

theorem return_one (v : X.1.obj.obj ⟨1⟩) : returnMap X 1 v = v :=
  (conjugationAction X).transport_one (trivial_normalized (𝕜 := k) G) _ v

theorem return_mul (x y : G) (v : X.1.obj.obj ⟨1⟩) :
    returnMap X y (returnMap X x v) = returnMap X (x*y) v := by
  have e := centralTransport_comp X x y (show 1*x=x*1 by simp) (show 1*y=y*1 by simp)
    v (show 1*(x*y)=(x*y)*1 by simp)
  simp only [doubleTheta,mul_one,div_one,Units.val_one,one_smul] at e
  exact e

theorem return_pow {v : X.1.obj.obj ⟨1⟩} (e : returnMap X a v = t • v) (m : ℕ) :
    returnMap X (a^m) v = t^m • v := by
  induction m with
  | zero => rw [pow_zero,pow_zero,one_smul,return_one]
  | succ m ih => rw [pow_succ,← return_mul,ih,map_smul,e,smul_smul,pow_succ]

theorem Weight.pow (e : Weight X a t) (m : ℕ) : Weight X (a^m) (t^m) := by
  obtain ⟨v,nv,h⟩ := e
  exact ⟨v,nv,return_pow h m⟩

theorem Weight.torsion (e : Weight X a t) (m : ℕ) (h : a^m = 1) : t^m = 1 := by
  obtain ⟨v,nv,f⟩ := e.pow m
  apply smul_left_injective k nv
  dsimp only
  rw [← f,h,return_one,one_smul]

variable [Finite G]

theorem Weight.generates (e : Weight X a t) (ha : a ∈ R) (ht : IsPrimitiveRoot t (Nat.card R)) :
    Subgroup.zpowers a = R := by
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha)
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd (orderOf_pos a)
    ((ht.pow_eq_one_iff_dvd _).mp (e.torsion _ (pow_orderOf_eq_one _)))

theorem Weight.at_generator (e : Weight X a t) (ha : a ∈ R) (ht : IsPrimitiveRoot t (Nat.card R))
    (g : Subgroup.zpowers b = R) :
    ∃ u : k, IsPrimitiveRoot u (Nat.card R) ∧ Weight X b u := by
  have h := e.generates ha ht
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr
    (show b ∈ Subgroup.zpowers a by rw [h,← g]; exact Subgroup.mem_zpowers _)
  change a^i = b at hi
  have eq : orderOf (a^i) = Nat.card R := by rw [hi,← Nat.card_zpowers,g]
  have ea : orderOf a = Nat.card R := by rw [← Nat.card_zpowers,h]
  refine ⟨t^i,IsPrimitiveRoot.iff_orderOf.mpr ?_,hi ▸ e.pow i⟩
  have ht' : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.card_pos,ht.pow_eq_one⟩
  rw [ht'.orderOf_pow t i,← ht.eq_orderOf,← ea,← orderOf_pow,eq,ea]

omit [Finite G] in
theorem Weight.conj (e : Weight X a t) (h : IsConj a b) : Weight X b t := by
  obtain ⟨v,nv,f⟩ := e
  obtain ⟨g,rfl⟩ := isConj_iff.mp h
  refine ⟨returnMap X g⁻¹ v,?_,?_⟩
  · intro q
    have d := congrArg (returnMap X g) q
    rw [return_mul,inv_mul_cancel,return_one,map_zero] at d
    exact nv d
  rw [return_mul,← mul_assoc,inv_mul_cancel_left,← return_mul,f,map_smul]

end CatLib.TwistedGradedVec