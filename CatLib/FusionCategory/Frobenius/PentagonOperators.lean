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
variable {r n : ℕ} (Q : Packets n) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : Representation ℂ (Ordered r 4) V} {ρ : Representation ℂ (Ordered r n) V}
  {μ ν : Hodge.Weighted.Weights (Ordered r 4)}

open External


namespace Table

local instance : Fintype Side := Fintype.ofFinite _

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {R : Point κ → Representation ℂ (Ordered r n) V} {S : Set (Ordered r n)}


abbrev Input (S : Set (Ordered r n)) (V : Type) := (S → V) × V

variable (a : Reader R S) (φ : Point κ)

def data (x : Input S V) (g : Ordered r n) : V := a.read φ g x.1

def equations (i : Ordered r n × Ordered r n) : Input S V →ₗ[ℂ] V :=
  ((a.read φ (i.1*i.2) - ((R φ i.1).comp (a.read φ i.2) + a.read φ i.1))).comp
    (LinearMap.fst _ _ _)

def rhs : Input S V →ₗ[ℂ] Output V where
  toFun x := target Q (R φ) (data a φ x) x.2
  map_add' v w := by
    funext i
    cases i <;> simp [target,data,diff,map_add,add_sub_add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [target,data,diff,map_smul,smul_sub]

def coefficient (g : Ordered r 4) : Input S V →ₗ[ℂ] Output V where
  toFun x := column Q (R φ) (data a φ x) x.2 g
  map_add' v w := by
    funext i
    cases i <;> simp [column,data,diff,map_add,add_sub_add_comm]
  map_smul' c v := by
    funext i
    cases i <;> simp [column,data,diff,map_smul,smul_sub]

def vertices (ρ : Representation ℂ (Ordered r n) V) : (Flag → V) →ₗ[ℂ] Output V where
  toFun := auxiliary Q ρ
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

variable [Finite S]

theorem solves (μ : Hodge.Weighted.Weights (Ordered r 4)) :
    Solves μ (defects (equations a φ) (vertices Q (R φ))) (coefficient Q a φ) (rhs Q a φ) ↔
      FaceConditions Q μ (R φ) := by
  rw [solves_defects,← iff_conditions]
  constructor
  · intro h b z
    let x : Input S V := (restrict (V := V) b S,z)
    have e : data a φ x = b.val := funext fun g => a.eval φ g b
    have k := h x ((equations_iff a φ x).mpr (e.symm ▸ b.2))
    change ∃ u, target Q _ (data a φ x) z = lift μ (column Q _ (data a φ x) z) + auxiliary Q _ u at k
    rw [e] at k
    exact k
  intro h x e
  exact h ⟨_,(equations_iff a φ x).mp e⟩ x.2

theorem feasible :
    Feasible (equations a φ) (vertices Q (R φ)) (coefficient Q a φ) (rhs Q a φ) ↔
      ∃ μ : Hodge.Weighted.Weights (Ordered r 4), FaceConditions Q μ (R φ) := by
  exact exists_congr fun μ => (solves_defects μ _ _ _ _).symm.trans (solves Q a φ μ)

end Table

end CatLib.Frobenius.Growth.Torus
