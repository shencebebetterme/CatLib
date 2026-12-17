/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:09:25 +08:00
-/
module

public import CatLib.Modular.WZW.Balancing
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms

/-! # Deriving the ambient WZW Hopf-link formula by balancing

Suppose that tensor products of alcove objects have the stated
multiplicities up to negligible summands, and their twists and dimensions
are known. Taking the trace of the twist on a tensor product in two ways
gives the Hopf-link formula. All computations take place before quotienting.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace RibbonStructure
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (r : RibbonStructure C)

/-- The contribution of a summand to the trace of a natural twist. -/
private theorem trace_twist_summand {X Y : C} (p : X ⟶ Y) (i : Y ⟶ X)
    (e : i ≫ p = 𝟙 Y) :
    r.traceLinear ℂ X ((p ≫ i) ≫ r.θ.hom.app X) = r.traceLinear ℂ Y (r.θ.hom.app Y) := by
  have n : i ≫ r.θ.hom.app X = r.θ.hom.app Y ≫ i := r.θ.hom.naturality i
  change (r.trace _).asHom = (r.trace _).asHom
  erw [Category.assoc, n, r.trace_cyclic, Category.assoc, e, Category.comp_id]

/-- The twist traces add over all summands of a biproduct and a
negligible complement contributes zero. -/
theorem trace_twist_split {X Z : C} {I : Type} [Fintype I]
    (V : I → C) [HasBiproduct V] [HasBinaryBiproduct (⨁ V) Z]
    (e : X ≅ (⨁ V) ⊞ Z) (hz : NegligibleObject r Z) :
    r.traceLinear ℂ X (r.θ.hom.app X) = ∑ i, r.traceLinear ℂ (V i) (r.θ.hom.app (V i)) := by
  have conj := r.trace_twist_summand e.hom e.inv e.inv_hom_id
  rw [e.hom_inv_id, Category.id_comp] at conj
  rw [conj]
  have h : r.traceLinear ℂ ((⨁ V) ⊞ Z) (r.θ.hom.app ((⨁ V) ⊞ Z)) =
      r.traceLinear ℂ (⨁ V) (r.θ.hom.app (⨁ V)) := by
    have z : r.traceLinear ℂ Z (r.θ.hom.app Z) = 0 := hz _
    erw [← Category.id_comp (r.θ.hom.app ((⨁ V) ⊞ Z)), ← biprod.total,
      Preadditive.add_comp, map_add, r.trace_twist_summand _ _ biprod.inl_fst,
      r.trace_twist_summand _ _ biprod.inr_snd, z, add_zero]
  erw [h, ← Category.id_comp (r.θ.hom.app (⨁ V)), ← biproduct.total,
    Preadditive.sum_comp, map_sum]
  exact Finset.sum_congr rfl fun i _ => r.trace_twist_summand _ _ (biproduct.ι_π_self V i)

/-- Balancing identifies the twist trace with the Hopf link weighted
by the two scalar twists. -/
theorem trace_twist_tensor {X Y : C} {x y : ℂ}
    (hx : r.θ.hom.app X = x • 𝟙 X) (hy : r.θ.hom.app Y = y • 𝟙 Y) :
    r.traceLinear ℂ (X ⊗ Y) (r.θ.hom.app (X ⊗ Y)) =
      (x * y) • (r.trace (doubleBraiding X Y).hom).asHom := by
  rw [r.tensor, hx, hy, tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    id_whiskerRight, whiskerLeft_id, Linear.comp_smul, Category.comp_id,
    smul_smul, map_smul]
  rw [mul_comm]
  rfl

end RibbonStructure

namespace WZW
variable (t : DynkinType) (k : ℕ)

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (r : RibbonStructure C) (V : Weight t k → C)

/-- A direct decomposition with multiplicities given by the WZW character
product and with an arbitrary negligible summand. -/
def TensorSplit (a b : Weight t k) : Prop :=
  ∃ (m : Weight t k → ℕ) (Z : C),
    (∀ c, (m c : ℂ) = t.verlinde k a b c) ∧ NegligibleObject r Z ∧
    Nonempty (V a ⊗ V b ≅ (⨁ fun j : Σ c, Fin (m c) => V j.1) ⊞ Z)

variable (twist : ∀ i, r.θ.hom.app (V i) = i.twist • 𝟙 (V i))
  (dim : ∀ i, (r.trace (𝟙 (V i))).asHom = (i.qdim : ℂ) • 𝟙 (𝟙_ C))
include twist dim

/-- Evaluating the trace of the tensor-product twist on its simple
summands gives the twisted dimension sum. -/
theorem trace_twist_of_split (a b : Weight t k) (split : TensorSplit t k r V a b) :
    r.traceLinear ℂ (V a ⊗ V b) (r.θ.hom.app (V a ⊗ V b)) =
      (∑ c, t.verlinde k a b c * c.twist * (c.qdim : ℂ)) • 𝟙 (𝟙_ C) := by
  obtain ⟨m,Z,hm,hz,⟨e⟩⟩ := split
  rw [r.trace_twist_split (fun j : Σ c, Fin (m c) => V j.1) e hz,
    Fintype.sum_sigma, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro c _
  have d : r.traceLinear ℂ (V c) (𝟙 _) = (c.qdim : ℂ) • 𝟙 (𝟙_ C) := dim c
  simp only [twist, map_smul, d, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, hm, smul_smul, mul_assoc]

/-- Balancing and the normalized WZW character product determine the
double-braid trace in the ambient ribbon category. -/
theorem hopfLink_of_split (a b : Weight t k) (split : TensorSplit t k r V a b) :
    t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) •
      (r.trace (doubleBraiding (V a) (V b)).hom).asHom =
        t.normalizedS k a b • 𝟙 (𝟙_ C) := by
  apply smul_right_injective (𝟙_ C ⟶ 𝟙_ C) (mul_ne_zero a.twist_ne_zero b.twist_ne_zero)
  dsimp only
  rw [smul_comm, ← r.trace_twist_tensor (twist a) (twist b),
    trace_twist_of_split t k r V twist dim a b split, smul_smul, t.balancing, smul_smul,
    mul_right_comm]

end WZW
end CatLib
