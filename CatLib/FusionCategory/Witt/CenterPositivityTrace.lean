/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:25:41 +08:00
-/
module

public import CatLib.FusionCategory.FrobeniusSeparability
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.TensorCategory.Ribbon.ScalarTrace
public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Twisted Casimir elements and ribbon dimensions

If a commutative algebra `A` has simple regular module, an endomorphism
`f` preserving multiplication satisfies `tr(d_A ∘ f) = 0` unless `f = id`.
The argument uses the operator `D = μ ∘ (f ⊗ id) ∘ Δ`, which obeys
`D(ab) = D(a)b = f(a)D(b)`. Its nonvanishing forces it to be invertible
as a regular-module endomorphism. Applying this to `f = θ_A` shows that
a connected étale algebra of nonzero ribbon dimension has trivial twist.

See Davydov, Müger, Nikshych and Ostrik, *The Witt group of non-degenerate
braided fusion categories*, §3, for connected étale algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

namespace FrobeniusPairing
section
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    {s : A ⟶ A ⊗ A} (hs : IsBimoduleComultiplication s) (f : A ⟶ A)

/-- The operation `a ↦ ∑ f(a₁) a₂` for a bimodule map `a ↦ ∑ a₁ ⊗ a₂`. -/
def twistedProduct (s : A ⟶ A ⊗ A) (f : A ⟶ A) : A ⟶ A := s ≫ f ▷ A ≫ μ[A]

include hs in
/-- Right linearity of the twisted product, `D(ab) = D(a)b`. -/
theorem twistedProduct_right :
    μ[A] ≫ twistedProduct s f = twistedProduct s f ▷ A ≫ μ[A] := by
  unfold twistedProduct
  rw [← Category.assoc, hs.2]
  calc
    _ = s ▷ A ≫ (f ▷ A) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := by
      rw [Category.assoc, Category.assoc, whisker_exchange_assoc f μ[A]]
      monoidal
    _ = _ := by rw [← MonObj.mul_assoc]; monoidal

include hs in
/-- If `f(ab) = f(a)f(b)`, the left action satisfies `D(ab) = f(a)D(b)`. -/
theorem twistedProduct_left (hf : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[A]) :
    μ[A] ≫ twistedProduct s f = (f ⊗ₘ twistedProduct s f) ≫ μ[A] := by
  unfold twistedProduct
  rw [← Category.assoc, hs.1, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, hf]
  calc
    _ = A ◁ s ≫ (α_ A A A).inv ≫ (f ⊗ₘ f) ▷ A ≫ μ[A] ▷ A ≫ μ[A] := by monoidal
    _ = _ := by
      rw [MonObj.mul_assoc, tensorHom_def f f, tensorHom_def f _, whiskerLeft_comp,
        Category.assoc, Category.assoc, ← whisker_exchange_assoc f s]
      monoidal

variable [BraidedCategory C] [IsCommMonObj A]
include hs in
/-- For a commutative algebra the invertible twisted product detects `f = id`. -/
theorem eq_id_of_isIso_twistedProduct (hf : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[A])
    [IsIso (twistedProduct s f)] : f = 𝟙 A := by
  let D := twistedProduct s f
  have left : μ[A] ≫ D = (f ⊗ₘ D) ≫ μ[A] := twistedProduct_left hs f hf
  have right : μ[A] ≫ D = D ▷ A ≫ μ[A] := twistedProduct_right hs f
  have hd : μ[A] ≫ D = A ◁ D ≫ μ[A] := by
    rw [← IsCommMonObj.mul_comm (X := A), Category.assoc, right,
      BraidedCategory.braiding_naturality_right_assoc]
  have m : f ▷ A ≫ μ[A] = μ[A] := by
    apply (cancel_epi (A ◁ D)).mp
    rw [← tensorHom_def'_assoc, ← left, hd]
  apply (cancel_epi (ρ_ A).hom).mp
  rw [← rightUnitor_naturality, Category.comp_id, ← MonObj.mul_one, ← whisker_exchange_assoc, m]

end
section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A]
    [Simple (RightModules.regular A)]

include k in
/-- The Drinfeld trace of a multiplicative endomorphism of a commutative
algebra with simple regular module vanishes unless the endomorphism is `id`. -/
theorem eq_id_of_drinfeldTrace_ne_zero (f : A ⟶ A) (hf : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[A])
    (hn : (leftQuantumTrace (f ≫ (drinfeldIso A).hom)).asHom ≠ 0) : f = 𝟙 A := by
  obtain ⟨t, ht⟩ := FusionCenter.regular_trace_unit (f ≫ (drinfeldIso A).hom) η[A] μ[A] (MonObj.one_mul _)
  have nt : t ≠ 0 := fun z => hn (by rw [← ht, z, comp_zero])
  let : IsIso (toDual t) := isIso_of_simple_regular k nt
  let : ExactPairing A A := exactPairing t
  have cap : ε_ A A = μ[A] ≫ t := toDual_evaluation t
  have tr : η_ A A ≫ f ▷ A ≫ μ[A] ≫ t = (leftQuantumTrace (f ≫ (drinfeldIso A).hom)).asHom := by
    change (η_ A (Aᘁ) ≫ A ◁ inv (toDual t)) ≫ f ▷ A ≫ μ[A] ≫ t =
      η_ A (Aᘁ) ≫ (f ≫ (drinfeldIso A).hom) ▷ (Aᘁ : C) ≫ ε_ _ _
    rw [Category.assoc, comp_whiskerRight, Category.assoc, FusionCenter.drinfeldIso_evaluation,
      whisker_exchange_assoc, ← IsCommMonObj.mul_comm (X := A), Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← toDual_evaluation, ← comp_whiskerRight_assoc,
      IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
  let s := comul A
  have hs := comul_bimodule t cap
  let u : RightModules.regular A ⟶ RightModules.regular A :=
    ⟨twistedProduct (A := A) s f, (twistedProduct_right hs f).symm⟩
  have nu : u ≠ 0 := by
    intro z
    have za : twistedProduct s f = 0 := congrArg Monad.Algebra.Hom.f z
    apply hn
    rw [← tr, ← unit_comul]
    change (η[A] ≫ s) ≫ _ = _
    simpa only [twistedProduct, Category.assoc] using
      (show η[A] ≫ twistedProduct s f ≫ t = 0 by rw [za, zero_comp, comp_zero])
  let : IsIso u := isIso_of_hom_simple nu
  let : IsIso (twistedProduct s f) := (rightModuleMonad A).forget.map_isIso u
  exact eq_id_of_isIso_twistedProduct hs f hf

end
end FrobeniusPairing

/-- On a commutative algebra, the double braiding in the balancing axiom
cancels against multiplication, so `θ_A(ab) = θ_A(a)θ_A(b)`. -/
theorem BraidingTwist.mul_hom {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (r : BraidingTwist C) (A : C) [MonObj A] [IsCommMonObj A] :
    μ[A] ≫ r.θ.hom.app A = (r.θ.hom.app A ⊗ₘ r.θ.hom.app A) ≫ μ[A] := by
  have e := r.θ.hom.naturality μ[A]
  change μ[A] ≫ r.θ.hom.app A = r.θ.hom.app (A ⊗ A) ≫ μ[A] at e
  rw [e, r.tensor, doubleBraiding, Iso.trans_hom, Category.assoc, Category.assoc]
  let t : A ⟶ A := r.θ.hom.app A
  change (β_ A A).hom ≫ (β_ A A).hom ≫ (t ⊗ₘ t) ≫ μ[A] = (t ⊗ₘ t) ≫ μ[A]
  rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm,
    ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]

/-- In a ribbon fusion category, a connected étale algebra of nonzero
ribbon dimension is twist-free, `θ_A = id_A`. -/
theorem IsConnectedEtaleAlgebraObject.twist_eq_id_of_dimension_ne_zero
    {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
    (r : RibbonStructure C) (hn : FusionCenter.ribbonTrace k r A (𝟙 A) ≠ 0) :
    r.θ.hom.app A = 𝟙 A := by
  let := h.1.1
  let := RightModules.simple_regular_of_finrank_one k A (RightModules.semisimple_of_fusion k h.1.2 _) h.2
  apply FrobeniusPairing.eq_id_of_drinfeldTrace_ne_zero k _ (r.toBraidingTwist.mul_hom A)
  intro z
  apply hn
  change (TensorCategory.unitEndEquiv C k).symm (leftQuantumTrace
    (𝟙 A ≫ r.θ.hom.app A ≫ (drinfeldIso A).hom)) = 0
  rw [Category.id_comp, show leftQuantumTrace (r.θ.hom.app A ≫ (drinfeldIso A).hom) = 0 from End.ext z,
    map_zero]

end CatLib
