/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:02:44 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.TwoFactors

/-! # Bimodule parameters from two maps to the same quotient -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open SubgroupDatum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G Q k : Type} [Group G] [Group Q] [Field k]
local notation "Γ" => G × Gᵐᵒᵖ

variable (p q : G →* Q)

/-- The second projection reverses the opposite coordinate. -/
def graph : Subgroup (Γ) where
  carrier := {z | p z.1 = q z.2.unop⁻¹}
  one_mem' := by change p 1 = q (1 : G)⁻¹; simp
  mul_mem' {x y} (hx : p x.1 = q x.2.unop⁻¹) (hy : p y.1 = q y.2.unop⁻¹) := by
    change p (x.1 * y.1) = q (y.2.unop * x.2.unop)⁻¹
    rw [map_mul,hx,hy,mul_inv_rev,map_mul]
  inv_mem' {x} (hx : p x.1 = q x.2.unop⁻¹) := by
    change p x.1⁻¹ = q (x.2.unop⁻¹)⁻¹
    rw [map_inv,hx,map_inv q x.2.unop⁻¹]

theorem left_graph (x : G) : left G x ∈ graph p q ↔ p x = 1 := by
  change p x = q (1 : G)⁻¹ ↔ _
  rw [inv_one,map_one]

theorem right_graph (y : G) : right G y ∈ graph p q ↔ q y = 1 := by
  change p 1 = q (y⁻¹)⁻¹ ↔ _
  rw [map_one,inv_inv,eq_comm]

theorem graph_full (sur : Function.Surjective p) :
    (left G).range ⊔ graph p q = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,hx⟩ := sur (q z.2.unop⁻¹)
  let w : Γ := (x,z.2)
  have hw : w ∈ graph p q := hx
  have v : z*w⁻¹ ∈ (left G).range := ⟨(z*w⁻¹).1,Prod.ext rfl (by change 1 = z.2 * z.2⁻¹; simp)⟩
  simpa using ((left G).range ⊔ graph p q).mul_mem
    ((le_sup_left : (left G).range ≤ (left G).range ⊔ graph p q) v)
    ((le_sup_right : graph p q ≤ (left G).range ⊔ graph p q) hw)

theorem graph_admissible [Finite G] [CharZero k] (sur : Function.Surjective p)
    (μ : graph p q → graph p q → kˣ)
    (law : IsSubgroupAlgebraCochain (fun _ _ _ => 1) (graph p q) μ)
    (sep : ∀ y (hy : q y = 1), (∀ x (hx : p x = 1),
      μ ⟨left G x,(left_graph p q x).mpr hx⟩ ⟨right G y,(right_graph p q y).mpr hy⟩ =
      μ ⟨right G y,(right_graph p q y).mpr hy⟩ ⟨left G x,(left_graph p q x).mpr hx⟩) → y = 1) :
    Bitransitive.Admissible (graph p q) μ (left G).range (right G).range := by
  let : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  have c : ∀ {x y}, x ∈ (right G).range → y ∈ (left G).range → x*y=y*x := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact (commute y x).symm
  have sizes := (Nat.card_congr (MonoidHom.ofInjective (right_injective (G := G))).toEquiv).symm.trans
      (Nat.card_congr (MonoidHom.ofInjective (left_injective (G := G))).toEquiv)
  have t : Bitransitive.Admissible (graph p q) μ (right G).range (left G).range := by
    refine (Bitransitive.admissible_iff _ _ _ c μ law sizes).mpr ⟨graph_full p q sur,?_⟩
    rintro ⟨_,⟨y,rfl⟩,hy⟩ h
    have e := sep y ((right_graph p q y).mp hy) (fun x hx =>
      (div_eq_one.mp (h ⟨left G x,⟨x,rfl⟩,(left_graph p q x).mpr hx⟩)).symm)
    apply Subtype.ext
    change right G y = 1
    rw [e,map_one]
  exact ⟨t.2.1,t.1,t.2.2.2.1,t.2.2.1,t.2.2.2.2.2,t.2.2.2.2.1⟩

end CatLib.TwistedGradedVec.TwoFactors
