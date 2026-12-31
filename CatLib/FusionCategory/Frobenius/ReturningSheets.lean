/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:45:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PuncturedQuotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Group

/-! # Returning to each sheet of a finite cover. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


def power {D : Type} [Group D] (α : D →* D) : ℕ → D →* D
  | 0 => .id D
  | k+1 => α.comp (power α k)

theorem power_zero {D : Type} [Group D] (α : D →* D) (g : D) : power α 0 g = g := rfl

theorem power_succ {D : Type} [Group D] (α : D →* D) (k : ℕ) (g : D) :
    power α (k+1) g = α (power α k g) := rfl

theorem power_iterate {D : Type} [Group D] (α : D →* D) (k : ℕ) (g : D) :
    power α k g = α^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [power_succ,ih,iterate_succ_apply']

namespace Chart
variable (D : Chart x G) {α : F →* F} {σ : G →* G}

def Returns (α : F →* F) (σ : G →* G) : Prop :=
  (∀ g : F, g⁻¹ * α g ∈ D.sheet) ∧ ∃ v : G, ∀ j k : D.sheet, k.val = α j.val →
    D.map k = v * σ (D.map j) * v⁻¹

def Over (α : F →* F) (σ : G →* G) (u : F) (v : G) : Prop :=
  ∀ h : D.sheet, ∃ k : D.sheet,
    k.val = u * α h.val * u⁻¹ ∧ D.map k = v * σ (D.map h) * v⁻¹

variable {D} {u : F} {v : G}

theorem Over.permutation (h : D.Over α σ u v) (a : Surjective α) :
    ∃ τ : Equiv.Perm (F ⧸ D.sheet), ∀ g : F, τ g = ↑(α g * u⁻¹) := by
  let f : (F ⧸ D.sheet) → F ⧸ D.sheet :=
    Quotient.lift (fun g => ↑(α g * u⁻¹)) fun g t e => by
      obtain ⟨k,r,-⟩ := h ⟨_,QuotientGroup.leftRel_apply.mp e⟩
      apply QuotientGroup.eq.mpr
      have z := k.property
      rw [r] at z
      simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc] using z
  have sf : Surjective f := by
    intro w
    obtain ⟨g,e⟩ := a (w.out * u)
    refine ⟨g,?_⟩
    change ↑(α g * u⁻¹) = w
    rw [e,mul_inv_cancel_right]
    exact w.out_eq'
  exact ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sf,sf⟩,fun _ => rfl⟩

theorem Over.iterate (h : D.Over α σ u v)
    {τ : Equiv.Perm (F ⧸ D.sheet)} (e : ∀ g : F, τ g = ↑(α g * u⁻¹)) (k : ℕ) :
    ∃ b c, D.Over (power α k) (power σ k) b c ∧
      ∀ g : F, (τ^k) g = ↑(power α k g * b⁻¹) := by
  induction k with
  | zero =>
    refine ⟨1,1,fun l => ⟨l,?_⟩,fun _ => ?_⟩ <;> simp [power_zero]
  | succ k ih =>
    obtain ⟨b,c,d,p⟩ := ih
    refine ⟨u * α b,v * σ c,?_,?_⟩
    · intro l
      obtain ⟨m,y,z⟩ := d l
      obtain ⟨j,r,t⟩ := h m
      exact ⟨j,by rw [r,y,power_succ,map_mul,map_mul,map_inv]; group,
        by rw [t,z,power_succ,map_mul,map_mul,map_inv]; group⟩
    intro g
    rw [pow_succ',Equiv.Perm.mul_apply,p,e,power_succ,map_mul,map_inv,mul_inv_rev,mul_assoc]

theorem Over.returns (h : D.Over α σ u v)
    (s : ∀ g : F, (↑(α g * u⁻¹) : F ⧸ D.sheet) = ↑g) : D.Returns α σ := by
  have a := QuotientGroup.eq.mp (s 1).symm
  simp only [map_one,one_mul,inv_one] at a
  let w := (⟨u,inv_mem_iff.mp a⟩ : D.sheet)
  refine ⟨fun g => ?_,(D.map w)⁻¹ * v,fun l k e => ?_⟩
  · have b := mul_mem (QuotientGroup.eq.mp (s g).symm) w.property
    simpa only [w,mul_assoc,inv_mul_cancel,mul_one] using b
  obtain ⟨m,t,d⟩ := h l
  have b : m = w * k * w⁻¹ := Subtype.ext (by
    change m.val = u * k.val * u⁻¹
    rw [e,t])
  have kk : k = w⁻¹ * m * w := by rw [b]; group
  rw [kk,map_mul,map_mul,map_inv,d]
  group

theorem Compatible.power (h : D.Compatible α σ) (a : Surjective α) :
    ∃ k : ℕ, 0 < k ∧ D.Returns (Pencil.power α k) (Pencil.power σ k) := by
  obtain ⟨u,v,t⟩ := h
  have d : D.Over α σ u v := t
  obtain ⟨τ,e⟩ := d.permutation a
  obtain ⟨b,c,l,f⟩ := d.iterate e (orderOf τ)
  exact ⟨_,orderOf_pos _,l.returns (fun g => by rw [← f,pow_orderOf_eq_one]; rfl)⟩

end Chart

end CatLib.Frobenius.Pencil
