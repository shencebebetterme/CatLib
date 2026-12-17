/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:04:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ContractionPorts
public import CatLib.FusionCategory.Frobenius.PackedBlock

/-! # Reducing all packed diagram tests to one operation at a time -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
open Function Bundle LocalTensor PlacePermutation TensorAxes
variable {I E : Type} {d : I → ℕ} (Y : ∀ i, Bundle C (Fin (d i)))
    (p : PivotalStructure C) (R : ExtraArrows C) (w : AbsoluteValue k ℝ≥0) (δ : k)

def OnPorts (A : LocalTensor d k) : Prop :=
  ∀ {E : Type} [DecidableEq E] (c : E → I) {O U : Finset E}
    (o : Ports Y c A.p O) (u : Ports Y c A.q U),
    Realizes p R w (fun e => Y (c e)) O U
      ((δ ^ (O.card - 1))⁻¹ • (fun x y => A.x (o.read x) (u.read y)))

variable {Y p R w δ} {S : Type} (A : S → LocalTensor d k)

theorem diagram_bounds [IsAlgClosed k] (hw : IsNonarchimedean w) (hL : IntegralLinks k p R)
    (hz : ∀ i, Resolved p R w δ (Y i)) (ha : ∀ s, OnPorts Y p R w δ (A s)) :
    DiagramBounds A δ w := by
  intro t n _ j h σ
  let : DecidableEq (support A t) := fun a b => Classical.propDecidable (a = b)
  let P := fun i : t => pad (A i.val).p (support A t)
  let Q := fun i : t => pad (A i.val).q (support A t)
  let c := fun e : Edges (total (P ∘ j)) => e.1.val
  refine closed_of_links hw hL (fun e => hz (c e)) ?_
  rintro _ _ _ ⟨a,rfl,rfl,rfl⟩
  let H := sub_support A t (j a)
  let o := Ports.atVertex Y (A (j a).val).p (P ∘ j) (fun _ => Equiv.refl _) a H rfl
  let u := Ports.atVertex Y (A (j a).val).q (Q ∘ j) (wire h σ) a H rfl
  have hh := ha (j a).val c o u
  rw [incident_card] at hh
  exact hh

end CatLib.Frobenius.Contraction
