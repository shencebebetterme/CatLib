/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:35:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Outer.Automorphisms


/-! # When does conjugation preserve the coproduct?
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Outer
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
local notation "ι" => BialgHom.id k H

variable (k)

/-- The two-tensor (a ⊗ a) Δ(a)⁻¹ in the even-left convention. -/
def defect (a : Hˣ) : (T₂)ˣ := square k H a * (deltaUnit k H a)⁻¹

variable {k}

theorem defect_cancel (a : Hˣ) :
    defect k a * deltaUnit k H a = square k H a := inv_mul_cancel_right _ _

theorem defect_inner (a : Hˣ) (b : H) :
    Algebra.TensorProduct.map (innerAut k a).toAlgHom (innerAut k a).toAlgHom (Δ b) =
      innerAut k (defect k a) (Δ (innerAut k a b)) := by
  rw [inner_tensor, map_inner]
  change _ = innerAut k (defect k a) (innerAut k (deltaUnit k H a) (Δ b))
  rw [inner_comp, defect_cancel]

theorem mem_bialgebraAut (e : H ≃ₐ[k] H) :
    e ∈ bialgebraAut k H ↔ ε ∘ e = ⇑ε ∧
      ∀ b : H, Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Δ b) = Δ (e b) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨funext (CoalgHomClass.counit_comp_apply f), CoalgHomClass.map_comp_comul_apply f⟩
  · rintro ⟨p,q⟩
    exact ⟨BialgEquiv.ofAlgEquiv e (AlgHom.ext (congrFun p)) (AlgHom.ext q),rfl⟩

/-- Precisely the conjugating units with invariant defect lift. -/
theorem mem_lifts (a : Hˣ) :
    a ∈ lifts k H ↔ ∀ b, Commute (Δ b) (defect k a).val := by
  change innerAut k a ∈ bialgebraAut k H ↔ _
  rw [mem_bialgebraAut, and_iff_right (show ε ∘ innerAut k a = ⇑ε from funext (inner_counit a))]
  constructor
  · intro h b
    obtain ⟨t,rfl⟩ := (innerAut k a).surjective b
    exact ((inner_fixed _ _).mp ((defect_inner a t).symm.trans (h t))).symm
  · intro h b
    rw [defect_inner, inner_fixed]
    exact (h _).symm

theorem defect_invariant (a : Hˣ) :
    binary k H (defect k a).val ∈ centralizer ι 2 ↔ a ∈ lifts k H := by
  rw [mem_centralizer, mem_lifts]
  refine forall_congr' fun b => ?_
  change Commute (diagonal k H 2 b) (binary k H (defect k a).val) ↔ _
  rw [diagonal_two]
  exact ⟨fun h => (binary k H).injective
    ((map_mul (binary k H) _ _).trans (h.eq.trans (map_mul (binary k H) _ _).symm)),
    fun h => h.map (binary k H)⟩

theorem defect_mul (a b : Hˣ) (hb : b ∈ lifts k H) :
    defect k (a*b) = defect k a * defect k b := by
  have p : Commute (deltaUnit k H a) (defect k b) :=
    Units.ext ((mem_lifts b).mp hb a.val).eq
  apply mul_right_cancel (b := deltaUnit k H (a*b))
  rw [defect_cancel, map_mul, map_mul, mul_assoc, ← mul_assoc (defect k b), ← p.eq,
    mul_assoc, defect_cancel, ← mul_assoc, defect_cancel]

theorem groupLike_unit (a : Hˣ) :
    a ∈ groupLikes k H ↔ deltaUnit k H a = square k H a :=
  (groupLike_iff a).trans ⟨fun h => Units.ext h, congrArg Units.val⟩

theorem defect_eq (a b : Hˣ) :
    defect k a = defect k b ↔ b⁻¹ * a ∈ groupLikes k H := by
  rw [groupLike_unit, map_mul, map_mul, map_inv, map_inv, eq_comm (a := (deltaUnit k H b)⁻¹ * _),
    inv_mul_eq_iff_eq_mul, ← mul_assoc, defect, defect, mul_inv_eq_iff_eq_mul]

end CatLib.ModuleObjects.Diagonal.Bar.Outer
