/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:27:15 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.Models.GradedVec.Twist.SubgroupDecomposition
public import CatLib.TensorCategory.QuantumTrace.Drinfeld
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Drinfeld trace on a sum of isotropic lines

The calculation takes place in the braided graded category itself and
does not assume characteristic zero, a ribbon twist or a semisimple center.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter
open scoped Classical MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
universe u
variable {k G : Type u} [Field k] [CommGroup G] [Finite G]
  (v : cocycles G kˣ) {H : Subgroup G}
local notation "hω" => Laws.pentagon v.property
local instance : BraidedCategory (Vec v) := twistedBraiding v.property

/-- The order of an isotropic subgroup is the trace of its line sum,
independently of all multiplication coefficients. -/
theorem drinfeld_trace_lines (diag : ∀ g : H, v.val.2 g g = 1)
    (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain v.val.1 H ψ) (X : Vec v)
    (dim : ∀ g : G, Module.finrank k (X.obj.obj ⟨g⟩) = if g ∈ H then 1 else 0) :
    (leftQuantumTrace (drinfeldIso X).hom).asHom = (Nat.card H : k) • 𝟙 (𝟙_ (Vec v)) := by
  let := Fintype.ofFinite H
  let Y : Vec v := supportedLines k (H : Set G) (Set.toFinite _)
  let L (a : H) : Vec v := line k a.val
  let j (a : H) : L a ⟶ Y := basisInclusion H (Set.toFinite _) a
  let e : X ≅ Y := isoSupportedLines k X (H : Set G) (Set.toFinite _) dim
  obtain ⟨p,hp,_,total⟩ := basis_presentation H hω ψ hψ
  have one (a : H) : leftQuantumTrace (drinfeldIso (L a)).hom = 1 := by
    let := (TwistedGradedVec.pointed v.val.1 hω (L a) (simple_line k a.val)).isEquivalence_tensorLeft
    apply drinfeld_trace_of_self
    rw [show (β_ (L a) (L a)).hom = _ from self_line v a.val, diag a, Units.val_one, one_smul]
  rw [drinfeld_trace_iso e, drinfeld_trace_sum j p hp total]
  simp_rw [one]
  rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  rfl

end CatLib.GradedVec.SubgroupAlgebra
