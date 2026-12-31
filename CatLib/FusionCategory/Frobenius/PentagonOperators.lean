/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:39:41 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.PentagonTable
public import CatLib.FusionCategory.Frobenius.OrbitCocycles

/-! # Pentagon operators on generator values

Cocycles are specified on a finite generating set. The relations are
imposed on every product by the reader, independently of a presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open groupCohomology Sphere Hodge Hodge.Weighted
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r 5) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}

open External


namespace Table

local instance : Fintype Side := Fintype.ofFinite _

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {R : Point κ → Representation ℂ (Ordered r 5) V} {S : Set (Ordered r 5)}


abbrev Input (S : Set (Ordered r 5)) (V : Type) := (S → V) × V

variable (a : Reader R S) (φ : Point κ)

def data (x : Input S V) (g : Ordered r 5) : V := a.read φ g x.1

def equations (i : Ordered r 5 × Ordered r 5) : Input S V →ₗ[ℂ] V :=
  ((a.read φ (i.1*i.2) - ((R φ i.1).comp (a.read φ i.2) + a.read φ i.1))).comp
    (LinearMap.fst _ _ _)

def rhs : Input S V →ₗ[ℂ] Output V where
  toFun x := target (R φ) (data a φ x) x.2
  map_add' v w := by
    funext i
    cases i <;> simp [target,data,diff,map_add,add_sub_add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [target,data,diff,map_smul,smul_sub]

def coefficient (g : Ordered r 4) : Input S V →ₗ[ℂ] Output V where
  toFun x := column (R φ) (data a φ x) x.2 g
  map_add' v w := by
    funext i
    cases i <;> simp [column,data,diff,map_add,add_sub_add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [column,data,diff,map_smul,smul_sub]

def vertices (ρ : Representation ℂ (Ordered r 5) V) : (Flag → V) →ₗ[ℂ] Output V where
  toFun := auxiliary ρ
  map_add' v w := by
    funext i
    cases i <;> simp [auxiliary,diff,map_add,add_sub_add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [auxiliary,diff,map_smul,smul_sub]

omit [FiniteDimensional ℂ V] in
theorem equations_iff (x : Input S V) :
    (∀ i, equations a φ i x = 0) ↔ data a φ x ∈ cocycles₁ (Rep.of (R φ)) := by
  rw [mem_cocycles₁_iff]
  exact ⟨fun e g h => sub_eq_zero.mp (e (g,h)),
    fun e i => sub_eq_zero.mpr (e i.1 i.2)⟩

include a in
theorem feasible :
    Feasible (equations a φ) (vertices (R φ)) (coefficient a φ) (rhs a φ) ↔
      ∃ μ : Hodge.Weighted.Weights (Ordered r 4), FaceConditions μ (R φ) := by
  unfold Feasible
  apply exists_congr
  intro μ
  rw [← iff_conditions]
  constructor
  · intro h b z
    let x : Input S V := (restrict (V := V) b S,z)
    have e : data a φ x = b.val := funext fun g => a.eval φ g b
    have k := h x ((equations_iff a φ x).mpr (e.symm ▸ b.2))
    change ∃ u, target _ (data a φ x) z = lift μ (column _ (data a φ x) z) + auxiliary _ u at k
    rw [e] at k
    exact k
  intro h x e
  exact h ⟨_,(equations_iff a φ x).mp e⟩ x.2

end Table

end CatLib.Frobenius.Growth.Torus
