/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:55:56 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointResolution
public import CatLib.TensorCategory.Ribbon.MonodromySquare

/-! # Negligibility of the outer adjoint summand

In the projected category the only intermediate summands that can
contribute to a second step back to the outer block have the twist of
the original label. The monodromy obstruction then kills this block.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
attribute [local instance] Abelian.hasFiniteBiproducts projectedTensorCategory
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian
local instance (priority := high) : MonoidalLinear ℂ h.AmbientQuotient :=
  h.projectedTensorCategory.toIsTensorCategory.toIsMultitensorCategory.toMonoidalLinear

variable (hk : 1 ≤ k) (a b : Weight t k)
local notation "P" => h.ambientProjection
local notation "Q" => h.projectedRibbon
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector
local notation "A" => h.projected a (h.dimension_nonzero a)
local notation "B" => h.projected b (h.dimension_nonzero b)
local notation "T" => a.integrableModule ⊗ b.integrableModule
local notation "R" => h.ribbonLine a (h.dimension_nonzero a) ⊗ h.ribbonLine b (h.dimension_nonzero b)

def productRetract {n : ℕ} (W : Fin n → t.TypeOneModules k)
    (e : (T) ≅ ⨁ W) (i : Fin n) : Retract (W i) (T) :=
  (show Retract (W i) (⨁ W) from
    ⟨biproduct.ι W i,biproduct.π W i,biproduct.ι_π_self _ _⟩).trans (Retract.ofIso e.symm)

def productPiece {n : ℕ} (W : Fin n → t.TypeOneModules k)
    (e : (T) ≅ ⨁ W) (i : Fin n) : h.RibbonAmbient :=
  let r := productRetract a b W e i
  let hg : h.cactus.good (W i) := h.cactus.good.prop_of_mono r.i (R).obj.property
  let hr := h.balancing.ribbonObjects.prop_of_mono
      (liftRetract h.cactus.good.ι ⟨W i,hg⟩ (R).obj r).i (R).property
  ⟨⟨W i,hg⟩,hr⟩

theorem productResolution {n : ℕ} (W : Fin n → t.TypeOneModules k)
    (e : (T) ≅ ⨁ W) :
    Resolves ((P).obj ∘ h.productPiece a b W e) ((A) ⊗ (B)) := by
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have d := (Resolves.biproduct (S := W) (id : Fin n → Fin n)).of_retract (Retract.ofIso e)
  exact (Resolves.of_fullyFaithful F (h.productPiece a b W e) (R) d).map (P)

theorem productPiece_closed (hz : a.WallSummandsVanish hk b)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (e : (T) ≅ ⨁ W)
    (j : Fin n) (hj : ∃ c : Weight t (k+1), Nonempty (W j ≅ c.closedModule hk)) :
    IsZero ((P).obj (h.productPiece a b W e j)) ∨ ∃ c : Weight t k,
      Nonempty ((P).obj (h.productPiece a b W e j) ≅ h.projected c (h.dimension_nonzero c)) := by
  obtain ⟨c,⟨f⟩⟩ := hj
  exact h.projected_closed_iso hk c f fun hc =>
    hz c hc ⟨(Retract.ofIso f.symm).trans (productRetract a b W e j)⟩

/-- The adjoint tensor square is supported on twists other than the
square of the adjoint twist. This condition is useful at low levels. -/
def AdjointSquareGap : Prop :=
  ∃ I : Type, ∃ V : I → h.AmbientQuotient, Resolves V ((B) ⊗ (B)) ∧
    ∀ i, ∃ w : ℂ, w ≠ b.twist*b.twist ∧ (Q).θ.hom.app (V i) = w • 𝟙 (V i)

private theorem projected_retract (c : Weight t k)
    (r : Nonempty (Retract c.integrableModule (T))) :
    Nonempty (Retract (h.projected c (h.dimension_nonzero c)) ((A) ⊗ (B))) := by
  obtain ⟨r⟩ := r
  exact ⟨h.survivorRetract (a := ⟨a,h.dimension_nonzero a⟩) (b := ⟨b,h.dimension_nonzero b⟩)
    (c := ⟨c,h.dimension_nonzero c⟩) r⟩

variable (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    (hz : a.WallSummandsVanish hk b)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector) ≠ 0)

include ha hb hz d hi in
private theorem outer_step (j : Fin n) :
    (Q).θ.hom.app ((P).obj (h.productPiece a b W e j)) =
        a.twist • 𝟙 ((P).obj (h.productPiece a b W e j)) ∨
      ∀ f : (P).obj (h.productPiece a b W e i) ⟶
        (P).obj (h.productPiece a b W e j) ⊗ (B), f = 0 := by
  by_cases hj : j = i
  · subst j
    let p : h.line a ⊗ h.line b ⟶ (h.productPiece a b W e i).obj :=
      h.cactus.good.homMk (e.hom ≫ biproduct.π W i)
    exact Or.inl (h.projected_outer_twist a b ha hb (d i) p hi)
  rcases h.productPiece_closed hk a b hz W e j (a.adjoint_other_closed hk b hb W d e i hi j hj)
      with z'|⟨c,⟨f⟩⟩
  · exact Or.inl (z'.eq_of_src _ _)
  by_cases hc : c = a
  · subst c
    left
    apply (cancel_mono f.hom).mp
    have w := (Q).θ.hom.naturality f.hom
    dsimp only [Functor.id_map] at w
    erw [← w,h.projected_twist,Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id]
  right
  intro g
  apply (cancel_mono (f.hom ▷ (B))).mp
  rw [zero_comp]
  have top : GradedHighest a.adjointSum.val (T).obj (z) := by
    change GradedHighest (a.val + t.adjointLabel) _ _
    rw [← hb]
    exact a.alcoveVector_highest.tensor b.alcoveVector_highest
  exact h.outer_to_other_product_zero (U := h.productPiece a b W e i) a b c ha hb (d i)
    (top.map (e.hom ≫ biproduct.π W i).hom hi) hc _ _ _

include ha hb hz d hi in
private theorem adjoint_kill
    (r : Nonempty (Retract b.integrableModule (b.integrableModule ⊗ b.integrableModule)) ∨
      (Nonempty (Retract a.integrableModule (T)) ∧ h.AdjointSquareGap b)) :
    t.probeValue k (W i) 0 = 0 := by
  let U := h.productPiece a b W e i
  let F := h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  let s : Retract ((P).obj U) ((A) ⊗ (B)) :=
    (liftRetract F U (R) (productRetract a b W e i)).map (P)
  let p : h.line a ⊗ h.line b ⟶ U.obj := h.cactus.good.homMk (e.hom ≫ biproduct.π W i)
  have tu : (Q).θ.hom.app ((P).obj U) = a.twist • 𝟙 ((P).obj U) :=
    h.projected_outer_twist a b ha hb (d i) p hi
  have zero : s.i = 0 := by
    refine (Q).toBraidingTwist.zero_of_square (h.productResolution a b W e)
      a.twist_ne_zero b.twist_ne_zero (b.adjoint_twist_ne_one hb)
      (h.projected_twist a _) (h.projected_twist b _) tu
      (h.outer_step hk a b ha hb hz W d e i hi) ?_ s.i
    exact r.imp (h.projected_retract b b b) (And.imp_left (h.projected_retract a b a))
  apply (h.projected_zero_iff_probe U (d i)).mp
  rw [IsZero.iff_id_eq_zero,← s.retract,zero,zero_comp]

include h in
theorem adjoint_top_vanish (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    (r : Nonempty (Retract b.integrableModule (b.integrableModule ⊗ b.integrableModule)))
    (hz : a.WallSummandsVanish hk b)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : (T) ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (z) ≠ 0) :
    t.probeValue k (W i) 0 = 0 :=
  h.adjoint_kill hk a b ha hb hz W d e i hi (Or.inl r)

theorem adjoint_top_vanish_of (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    (r : Nonempty (Retract a.integrableModule (T))) (sq : h.AdjointSquareGap b)
    (hz : a.WallSummandsVanish hk b)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : (T) ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (z) ≠ 0) :
    t.probeValue k (W i) 0 = 0 :=
  h.adjoint_kill hk a b ha hb hz W d e i hi (Or.inr ⟨r,sq⟩)

end CatLib.WZW.DynkinType.LongestAction
