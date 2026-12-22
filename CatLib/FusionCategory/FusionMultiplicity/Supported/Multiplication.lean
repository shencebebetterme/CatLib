/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:53:03 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Category
public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.Models.GradedVec.SupportedLines

/-! # Multiplying supported lines along fusion channels of coefficient one -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Supported
open CategoryTheory MonoidalCategory Limits FusionChannels
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (D : N.Recoupling k)

variable (k) in
abbrev obj (S : Set I) := GradedVec.supportedLines k S (Set.toFinite _)

def v (S : Set I) (a : I) : Fiber (obj k S) a := fun _ => 1

def coeff (S : Set I) (a : I) : Fiber (obj k S) a →ₗ[k] k :=
  if h : a ∈ S then LinearMap.proj ⟨h⟩ else 0

omit [DecidableEq I] in
theorem off {S : Set I} {a : I} (h : a ∉ S) (x : Fiber (obj k S) a) : x = 0 := by
  exact funext fun t : PLift (a ∈ S) => (h t.down).elim

omit [DecidableEq I] in
theorem coeff_v {S : Set I} {a : I} (h : a ∈ S) : coeff S a (v (k:=k) S a) = 1 := by
  rw [coeff,dite_eq_left h]; rfl

omit [DecidableEq I] in
theorem span (S : Set I) (a : I) (x : Fiber (obj k S) a) : coeff S a x • v S a = x := by
  by_cases h : a ∈ S
  · rw [coeff,dite_eq_left h]
    funext t
    change x ⟨h⟩ * 1 = x t
    rw [mul_one,Subsingleton.elim (⟨h⟩ : PLift (a ∈ S)) t]
  · rw [off h x]; simp

variable (N) in
def mul (S T U : Set I) : N.tensor (obj k S) (obj k T) ⟶ obj k U :=
  hom fun d => N.desc _ _ d fun a b _ => (coeff S a).smulRight ((coeff T b).smulRight (v U d))

theorem mul_v {S T : Set I} (U : Set I) {a b c : I} {i : M} (ha : a ∈ S) (hb : b ∈ T)
    (h : N.allows a b c i) :
    component (mul N S T U) c (N.pure _ _ a b c i (v S a) (v T b)) = v (k:=k) U c := by
  simp [mul,h,coeff_v ha,coeff_v hb]

variable (N) in
def one (S : Set I) : N.tensorUnit k ⟶ obj k S :=
  (homFromLine _ _).symm (v S N.unit)

omit [Fintype M] in
theorem one_v (S : Set I) :
    component (one N S) N.unit N.unitGenerator = v (k:=k) S N.unit :=
  (homFromLine _ _).apply_symm_apply _

theorem unit_left {S : Set I} (h : N.unit ∈ S) (T : Set I) :
    N.tensorHom (one N S) (𝟙 (obj k T)) ≫ mul N S T T = (N.leftUnitor (obj k T)).hom := by
  apply (cancel_epi (N.leftUnitor _).inv).mp
  rw [Iso.inv_hom_id]
  apply FusionChannels.hom_ext
  intro a
  apply LinearMap.ext
  intro x
  by_cases hx : a ∈ T
  · rw [← span T a x,map_smul,map_smul]
    simp only [component_comp,Rules.leftUnitor_inv_apply,Rules.tensorHom_pure,one_v,component_id,
      mul_v T h hx (show N.allows N.unit a a N.unitSlot from by simp [N.unit_left])]
  · simp [off hx x]

theorem unit_right {S : Set I} (h : N.unit ∈ S) (T : Set I) :
    N.tensorHom (𝟙 (obj k T)) (one N S) ≫ mul N T S T = (N.rightUnitor (obj k T)).hom := by
  apply (cancel_epi (N.rightUnitor _).inv).mp
  rw [Iso.inv_hom_id]
  apply FusionChannels.hom_ext
  intro a
  apply LinearMap.ext
  intro x
  by_cases hx : a ∈ T
  · rw [← span T a x,map_smul,map_smul]
    simp only [component_comp,Rules.rightUnitor_inv_apply,Rules.tensorHom_pure,one_v,component_id,
      mul_v T hx h (show N.allows a N.unit a N.unitSlot from by simp [N.unit_right])]
  · simp [off hx x]

variable (N) in
def Closed (S T U : Set I) : Prop :=
  ∀ a ∈ S, ∀ b ∈ T, ∀ c i, N.allows a b c i → c ∈ U

def TrivialOn (S T U : Set I) : Prop :=
  ∀ a ∈ S, ∀ b ∈ T, ∀ c ∈ U, ∀ d x, N.leftValid a b c d x →
    ∃ y, N.rightValid a b c d y ∧ D.F a b c d x y = 1 ∧
      ∀ z, N.rightValid a b c d z → z = y

theorem assoc {S T U ST TU : Set I} (V : Set I) (p : Closed N S T ST) (q : Closed N T U TU)
    (h : TrivialOn D S T U) :
    N.tensorHom (mul N S T ST) (𝟙 (obj k U)) ≫ mul N ST U V =
      assocHom D (obj k S) (obj k T) (obj k U) ≫
        N.tensorHom (𝟙 (obj k S)) (mul N T U TU) ≫ mul N S TU V := by
  apply N.leftTriple_hom_ext
  intro a b c d e i j x y z
  by_cases ha : a ∈ S
  swap
  · simp [off ha x]
  by_cases hb : b ∈ T
  swap
  · simp [off hb y]
  by_cases hc : c ∈ U
  swap
  · simp [off hc z]
  by_cases hi : N.allows a b e i
  swap
  · simp [pure,hi]
  by_cases hj : N.allows e c d j
  swap
  · simp [pure,hj]
  obtain ⟨⟨t,l,m⟩,hr,eq,unique⟩ := h a ha b hb c hc d (e,i,j)
    (Bool.and_eq_true_iff.mpr ⟨hi,hj⟩)
  obtain ⟨hl,hm⟩ := Bool.and_eq_true_iff.mp hr
  rw [← span S a x,← span T b y,← span U c z]
  simp only [map_smul,LinearMap.smul_apply,component_comp,Rules.tensorHom_pure,
    component_id,mul_v ST ha hb hi,mul_v V (p _ ha _ hb _ _ hi) hc hj,Rules.assocHom_pure]
  rw [Finset.sum_eq_single (t,l,m)]
  · simp only [eq,one_smul,Rules.tensorHom_pure,component_id,
      mul_v TU hb hc hl,mul_v V ha (q _ hb _ hc _ _ hl) hm]
  · intro r _ ne
    have e' : D.F a b c d (e,i,j) r = 0 := by
      by_contra nz
      exact ne (unique r (D.supportF _ _ _ _ _ _ nz).2)
    rw [e',zero_smul]
  · simp

end CatLib.FusionMultiplicity.Rules.Supported
