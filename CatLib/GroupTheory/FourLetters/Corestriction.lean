/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:47:18 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.KleinRestriction

/-! # Transfer of scalar cocycles and its commutator on the normal core -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {G H k : Type} [Group G] [Group H] [Field k]

theorem Detects.transport {x y : H} (d : Detects k x y) (e : H ≃* G) :
    Detects k (e x) (e y) := by
  refine ⟨by rw [← map_mul,d.comm,map_mul],by rw [← map_mul,d.sq,map_one],?_,?_⟩
  · intro j t
    obtain ⟨s,h⟩ := (classes_one_iff _).mp (d.trivial (along e.toMonoidHom j) t)
    apply (classes_one_iff _).mpr
    refine ⟨s ∘ e.symm,fun a b => ?_⟩
    simpa [along] using h (e.symm a) (e.symm b)
  · obtain ⟨j,n⟩ := d.witness
    exact ⟨along e.symm.toMonoidHom j,by simpa [along] using n⟩

theorem ratio_basis {x y : G} (d : Detects k x y) (xx : x*x=1)
    (j : scalarCocycles G kˣ) (e : j.val x y ≠ j.val y x)
    {u v : G} (a : u=x ∨ u=y ∨ u=x*y) (b : v=x ∨ v=y ∨ v=x*y) (n : u ≠ v) :
    ratio j u v = -1 := by
  have xy := ratio_sign j d.comm d.sq e
  have yx := ratio_sign j d.comm.symm xx (Ne.symm e)
  have r (z : G) : ratio j z z = 1 := div_self' _
  have p : ratio j x (x*y) = -1 := by rw [ratio_mul j rfl d.comm,r,xy,one_mul]
  have q : ratio j y (x*y) = -1 := by rw [ratio_mul j d.comm.symm rfl,r,yx,mul_one]
  have flip (s t : G) (h : ratio j s t = -1) : ratio j t s = -1 := by
    rw [show ratio j t s = (ratio j s t)⁻¹ from (inv_div _ _).symm,h,inv_neg,inv_one]
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    first | contradiction | exact xy | exact yx | exact p | exact q | exact flip _ _ p | exact flip _ _ q

namespace Transfer
variable (L : Subgroup G)
local notation "X" => G ⧸ L

def step (a : G) (x : X) : L :=
  ⟨(a • x).out⁻¹ * (a * x.out),by
    apply QuotientGroup.eq.mp
    rw [QuotientGroup.out_eq']
    exact congrArg (a • ·) (QuotientGroup.out_eq' x).symm⟩

theorem comp (a b : G) (x : X) :
    step L (a*b) x = step L a (b • x) * step L b x := by
  apply Subtype.ext
  simp only [step,Subgroup.coe_mul,mul_smul]
  group

section
variable [Finite G] (j : scalarCocycles L kˣ)
local instance : Fintype (G ⧸ L) := Fintype.ofFinite _

def corestrict : scalarCocycles G kˣ :=
  ⟨fun a b => ∏ x : X, j.val (step L a (b • x)) (step L b x),by
    intro a b c
    have u := Equiv.prod_comp (MulAction.toPerm c)
      (fun x : X => j.val (step L a (b • x)) (step L b x))
    change _ * (∏ x : X, j.val (step L a (b • x)) (step L b x)) =
      (∏ x : X, j.val (step L b (c • x)) (step L c x)) * _
    rw [← u,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro x _
    simp only [comp,mul_smul,MulAction.toPerm_apply]
    exact ScalarCocycle.law j _ _ _⟩

theorem commutator {a b : G} {t : kˣ}
    (ha : ∀ g : G, g⁻¹*a*g ∈ L) (hb : ∀ g : G, g⁻¹*b*g ∈ L)
    (e : ∀ g : G, ratio j ⟨_,ha g⟩ ⟨_,hb g⟩ = t) :
    ratio (corestrict L j) a b = t ^ L.index := by
  have fix (r : G) (h : ∀ g : G, g⁻¹*r*g ∈ L) (x : X) : r • x = x := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq.mpr (by rw [← mul_assoc]; exact h g :
      g⁻¹*(r*g) ∈ L)).symm
  have ret (r : G) (h : ∀ g : G, g⁻¹*r*g ∈ L) (x : X) :
      step L r x = ⟨_,h x.out⟩ := by
    apply Subtype.ext
    simp only [step,fix _ h,mul_assoc]
  unfold ratio corestrict
  dsimp only
  rw [← Finset.prod_div_distrib,Subgroup.index_eq_card,Nat.card_eq_fintype_card,
    ← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro x _
  rw [fix a ha,fix b hb,ret a ha,ret b hb]
  exact e _
end

variable [Finite G] [RootableBy kˣ ℕ]

theorem trivial (K : Subgroup G) [IsCyclic K] (h : L.index.Coprime K.index)
    (j : scalarCocycles G kˣ)
    (e : classes L kˣ ⟨fun a b => j.val a b,fun a b c => law j a.val b.val c.val⟩ = 1) :
    classes G kˣ j = 1 := by
  obtain ⟨s,t⟩ := (classes_one_iff _).mp e
  rw [← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes h (orderOf_dvd_of_pow_eq_one (pow_index j L s t))
    (orderOf_dvd_of_pow_eq_one (cyclic_index K _))

end Transfer
end CatLib.ScalarCocycle