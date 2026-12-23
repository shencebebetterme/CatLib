/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:25:05 +08:00
-/
module

public import CatLib.RepresentationTheory.SmallDegree
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Separable

/-! # Simultaneous weights of representations of elementary abelian groups -/

@[expose] public section
noncomputable section
namespace CatLib.SmallDegree
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k V G : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Group G] (ρ : G →* End k V) {p : ℕ}

abbrev Weight := {χ : G → k // ∃ x : V, x ≠ 0 ∧ ∀ g, ρ g x = χ g • x}

variable [CharZero k] [IsAlgClosed k] [IsMulCommutative G]
    (hp : 0 < p) (exp : ∀ g : G, g ^ p = 1)

omit [CharZero k] [IsAlgClosed k] [FiniteDimensional k V] in
theorem commuting (g h : G) : Commute (ρ g) (ρ h) := by
  change ρ g * ρ h = ρ h * ρ g
  rw [← map_mul,← map_mul,mul_comm' g h]

include hp exp
omit [IsAlgClosed k] [IsMulCommutative G] [FiniteDimensional k V] in
theorem ordinary (g : G) (a : k) : (ρ g).maxGenEigenspace a = (ρ g).eigenspace a := by
  have sep := Polynomial.separable_X_pow_sub_C (1 : k) (Nat.cast_ne_zero.mpr hp.ne') one_ne_zero
  have ss : (ρ g).IsSemisimple := by
    apply End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
    rw [map_sub,map_pow,Polynomial.aeval_X,← map_pow,exp,map_one,Polynomial.aeval_C,map_one,sub_self]
  exact ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a


omit [IsAlgClosed k] in
theorem weight_bound : Finite (Weight ρ) ∧ Nat.card (Weight ρ) ≤ finrank k V := by
  choose x hx he using fun χ : Weight ρ => χ.property
  have h := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo ρ
    (fun g t => End.mapsTo_maxGenEigenspace_of_comm (commuting ρ t g))
  have h' := h.comp (show Function.Injective (fun χ : Weight ρ => χ.val) from Subtype.val_injective)
  have li : LinearIndependent k x := by
    apply h'.linearIndependent _ _ hx
    intro χ
    apply (Submodule.mem_iInf _).mpr
    intro g
    rw [ordinary ρ hp exp]
    exact End.mem_eigenspace_iff.mpr (he χ g)
  have := li.finite
  let := Fintype.ofFinite (Weight ρ)
  exact ⟨li.finite,by rw [Nat.card_eq_fintype_card]; exact li.fintype_card_le_finrank⟩

theorem by_weights {motive : V → Prop} (x : V)
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a+b))
    (eig : ∀ (χ : Weight ρ) (y : V), (∀ g, ρ g y = χ.val g • y) → motive y) :
    motive x := by
  have h := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    ρ (fun g t _ => commuting ρ g t) (fun g => (ρ g).iSup_maxGenEigenspace_eq_top)
  have mem : x ∈ ⨆ χ : G → k, ⨅ g, (ρ g).maxGenEigenspace (χ g) := by rw [h]; trivial
  refine Submodule.iSup_induction (motive := motive) _ mem ?_ zero add
  intro χ y hy
  by_cases hz : y = 0
  · exact hz.symm ▸ zero
  have e (g : G) : ρ g y = χ g • y := by
    have t := (Submodule.mem_iInf _).mp hy g
    rw [ordinary ρ hp exp] at t
    exact End.mem_eigenspace_iff.mp t
  exact eig ⟨χ,y,hz,e⟩ y e

theorem scalar (g : G) (c : k) (h : ∀ χ : Weight ρ, χ.val g = c) : ρ g = c • 1 := by
  apply LinearMap.ext
  intro x
  refine by_weights ρ hp exp (motive := fun v => ρ g v = (c • (1 : End k V)) v) x
    (by simp) (fun a b i j => by rw [map_add,map_add,i,j]) ?_
  intro χ y e
  rw [e,h]; rfl

omit hp exp [CharZero k] [IsAlgClosed k] [IsMulCommutative G] [FiniteDimensional k V] in
def character (χ : Weight ρ) : G →* k where
  toFun := χ.val
  map_one' := by
    obtain ⟨x,hx,e⟩ := χ.property
    apply smul_left_injective k hx
    dsimp only
    rw [← e,map_one,End.one_apply,one_smul]
  map_mul' g t := by
    obtain ⟨x,hx,e⟩ := χ.property
    apply smul_left_injective k hx
    dsimp only
    rw [← e,map_mul,End.mul_apply,e,map_smul,e,mul_smul,smul_comm]

omit hp [CharZero k] [IsAlgClosed k] [IsMulCommutative G] [FiniteDimensional k V] in
def value (χ : Weight ρ) (g : G) : rootsOfUnity p k :=
  ⟨(character ρ χ).toHomUnits g,by
    rw [mem_rootsOfUnity,← map_pow,exp,map_one]⟩

omit [FiniteDimensional k V] [IsAlgClosed k] [IsMulCommutative G] [CharZero k] hp exp in
def evaluate (exp : ∀ g : G, g ^ p = 1) (χ : Weight ρ) : G →* rootsOfUnity p k where
  toFun := value ρ exp χ
  map_one' := Subtype.ext (map_one (character ρ χ).toHomUnits)
  map_mul' g t := Subtype.ext (map_mul (character ρ χ).toHomUnits g t)

omit hp exp in
theorem weight_exists [Nontrivial V] (hp : 0 < p) (exp : ∀ g : G, g ^ p = 1) :
    Nonempty (Weight ρ) := by
  by_contra hn
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  exact hx (by_weights ρ hp exp (motive := fun y => y = 0) x rfl
    (by rintro _ _ rfl rfl; simp) (fun χ => (hn ⟨χ⟩).elim))

omit [CharZero k] [IsAlgClosed k] [IsMulCommutative G] exp in
theorem cardinal {I : Type*} [Finite I] (r : I → G →* rootsOfUnity p k)
    (h : ∀ g, (∀ i, r i g = 1) → g = 1) :
    Nat.card G ≤ p ^ Nat.card I := by
  have : NeZero p := ⟨hp.ne'⟩
  let f (g : G) (i : I) := r i g
  have inj : Function.Injective f := by
    intro a b e
    apply div_eq_one.mp
    apply h
    intro i
    rw [map_div,div_eq_one]
    exact congrFun e i
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun] at b
  exact b.trans (Nat.pow_le_pow_left (card_rootsOfUnity k p) _)

/-- Projective faithfulness saves one character. -/
theorem projective_bound [Nontrivial V]
    (proj : ∀ g : G, ∀ c : k, ρ g = c • (1 : End k V) → g = 1) :
    Nat.card G ≤ p ^ (finrank k V - 1) := by
  classical
  obtain ⟨finite,b⟩ := weight_bound ρ hp exp
  let := Fintype.ofFinite (Weight ρ)
  obtain ⟨a⟩ := weight_exists ρ hp exp
  let I := {χ : Weight ρ // χ ≠ a}
  have d : Nat.card I = Nat.card (Weight ρ) - 1 := by
    unfold I
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype_compl (· = a)]
    simp
  refine le_trans (cardinal hp (fun i : I => evaluate ρ exp i.val / evaluate ρ exp a) ?_)
    (Nat.pow_le_pow_right hp (d.le.trans (Nat.sub_le_sub_right b _)))
  intro g hg
  apply proj g (a.val g)
  apply scalar ρ hp exp
  intro χ
  by_cases e : χ = a
  · rw [e]
  have h : evaluate ρ exp χ g / evaluate ρ exp a g = 1 := hg ⟨χ,e⟩
  exact congrArg (fun u : rootsOfUnity p k => (u.val : k)) (div_eq_one.mp h)


variable (b : V →ₗ[k] V →ₗ[k] k) (nd : ∀ x, x ≠ 0 → ∃ y, b x y ≠ 0)
    (inv : ∀ (g : G) x y, b (ρ g x) y = b x (ρ g⁻¹ y))

include nd inv in
theorem inverse_weight (χ : Weight ρ) :
    ∃ ψ : Weight ρ, ∀ g, ψ.val g = χ.val g⁻¹ := by
  obtain ⟨x,hx,he⟩ := χ.property
  obtain ⟨y,hy⟩ := nd x hx
  by_contra h
  apply hy
  refine by_weights ρ hp exp (motive := fun z => b x z = 0) y (map_zero _)
    (fun a c i j => by rw [map_add,i,j,add_zero]) ?_
  intro ψ z hz
  by_contra ne
  apply h
  refine ⟨ψ,fun g => ?_⟩
  have e := inv g⁻¹ x z
  rw [inv_inv,he,hz,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at e
  exact mul_right_cancel₀ ne e.symm

include nd inv in
/-- For a self-dual faithful representation in odd exponent, only one character
from each inverse pair is needed. -/
theorem selfdual_bound (odd : Odd p) (faith : ∀ g, ρ g = 1 → g = 1) :
    Nat.card G ≤ p ^ (finrank k V / 2) := by
  classical
  obtain ⟨finite,bound⟩ := weight_bound ρ hp exp
  let := Fintype.ofFinite (Weight ρ)
  let e := Fintype.equivFin (Weight ρ)
  let : LinearOrder (Weight ρ) := LinearOrder.lift' e e.injective
  choose d hd using inverse_weight ρ hp exp b nd inv
  have dd : Function.Involutive d := by
    intro χ
    apply Subtype.ext
    funext g
    rw [hd,hd,inv_inv]
  let I := {χ : Weight ρ // χ < d χ}
  have size : Nat.card I ≤ finrank k V / 2 := by
    let f : I → Weight ρ := Subtype.val
    have inj : Function.Injective f := Subtype.val_injective
    have dis (a c : I) : f a ≠ (d ∘ f) c := by
      change a.val ≠ d c.val
      intro h
      have t := a.property
      rw [h,dd c.val] at t
      exact (not_lt.mpr c.property.le) t
    have l := Nat.card_le_card_of_injective _ (inj.sumElim (dd.injective.comp inj) dis)
    rw [Nat.card_sum] at l
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_two]
    exact l.trans bound
  refine le_trans (cardinal hp (fun i : I => evaluate ρ exp i.val) ?_)
    (Nat.pow_le_pow_right hp size)
  intro g hg
  have step (χ : Weight ρ) (h : χ < d χ) : χ.val g = 1 :=
    congrArg (fun u : rootsOfUnity p k => (u.val : k)) (hg ⟨χ,h⟩)
  have chi (χ : Weight ρ) : χ.val g = 1 := by
    have sq : χ.val g * (d χ).val g = 1 := by
      rw [hd]
      change character ρ χ g * character ρ χ g⁻¹ = 1
      rw [← map_mul,mul_inv_cancel,map_one]
    rcases lt_trichotomy χ (d χ) with i|i|i
    · exact step χ i
    · rw [← i,← pow_two] at sq
      obtain ⟨n,hn⟩ := odd
      have t : χ.val g ^ p = 1 := by
        change (character ρ χ g)^p = 1
        rw [← map_pow,exp,map_one]
      rwa [hn,pow_succ,pow_mul,sq,one_pow,one_mul] at t
    · have h := step (d χ) (by rw [dd χ]; exact i)
      rwa [h,mul_one] at sq
  apply faith
  simpa using scalar ρ hp exp g 1 chi

end CatLib.SmallDegree
