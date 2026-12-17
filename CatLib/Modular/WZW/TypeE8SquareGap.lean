/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:03:43 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8LevelTwoTwist
public import CatLib.Modular.WZW.AdjointSupport
public import CatLib.Modular.WZW.TypeE8Square

/-! # The E₈ adjoint step at level two

At level two, a nonzero outer summand would force a copy of the starting
label in the same product by the diagonal test. Applied to the adjoint
itself, this supplies the missing retract of its square. Thus the square
has alcove support, and the gap in the three twists then excludes every
other outer summand. Above level two the fixed square retract suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open CategoryTheory MonoidalCategory Limits DynkinType
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 170000
attribute [local instance] Abelian.hasFiniteBiproducts LongestAction.projectedTensorCategory
variable {k : ℕ} (hk : 2 ≤ k) (h : E₈.LongestAction k)
local instance (priority := high) : Abelian h.AmbientQuotient := h.projectedTensorCategory.abelian
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "L" => Weight E₈ k
local notation "D" => adjoint hk
local notation "B" => h.projected (D) (h.dimension_nonzero (D))

/-- A nonzero outer trace forces a split diagonal copy. This implication
is only used at level two. -/
def DiagonalRetracts : Prop :=
  ∀ (a : L), E₈.level a.val = k → ∀ {n : ℕ} (W : Fin n → E₈.TypeOneModules k),
    (∀ j, Indecomposable (W j)) →
    ∀ (e : a.integrableModule ⊗ (D).integrableModule ≅ ⨁ W) (i : Fin n),
    (e.hom ≫ biproduct.π W i).hom.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] (D).alcoveVector) ≠ 0 →
    E₈.probeValue k (W i) 0 ≠ 0 →
    Nonempty (Retract a.integrableModule (a.integrableModule ⊗ (D).integrableModule))

variable (hz : ∀ a : Weight E₈ k, Weight.WallSummandsVanish (le_trans (by decide) hk) a (adjoint hk))

include hz in
theorem square_support (hd : DiagonalRetracts hk) :
    simpleSupport h.survivingSupport ((B) ⊗ (B)) := by
  apply h.surviving_adjoint_support_of (K) (D) (D) rfl (hz _)
  intro ha n W d e i hi
  by_contra hn
  have r := hd (D) ha W d e i hi hn
  exact hn (h.adjoint_top_vanish (K) (D) (D) ha rfl r (hz _) W d e i hi)

include hz in
theorem squareGap (he : k = 2) (hd : DiagonalRetracts hk) :
    h.AdjointSquareGap (D) := by
  have hs := square_support hk h hz hd
  obtain ⟨n,w,⟨e⟩⟩ := (h.projected_semisimple ((B) ⊗ (B))).exists_rep_decomposition
  let V := fun i => (w i).rep
  have r := (Resolves.biproduct (S := V) (id : Fin n → Fin n)).of_retract (Retract.ofIso e)
  refine ⟨Fin n,V,r,?_⟩
  intro i
  obtain ⟨a,ha⟩ := simpleSupport.mem_of_decomposition h.survivingSupport hs w e i
  have gap : a.val.twist ≠ (D).twist * (D).twist := by
    subst k
    exact level_two_twist_gap _
  let f : V i ≅ h.survivingLine a :=
    eqToIso (congrArg SimpleClass.rep ha.symm) ≪≫ h.survivingRepIso a
  refine ⟨a.val.twist,gap,?_⟩
  apply (cancel_mono f.hom).mp
  have eq := h.projectedRibbon.θ.hom.naturality f.hom
  dsimp only [Functor.id_map] at eq
  erw [← eq,h.projected_twist,Linear.comp_smul,Linear.smul_comp,Category.id_comp,Category.comp_id]

variable (hd : k = 2 → DiagonalRetracts hk)
include hz hd

include h in
theorem top_vanish (a : L) (ha : E₈.level a.val = k) {n : ℕ}
    (W : Fin n → E₈.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : a.integrableModule ⊗ (D).integrableModule ≅ ⨁ W) (i : Fin n)
    (hi : (e.hom ≫ biproduct.π W i).hom.val.hom.hom (a.alcoveVector ⊗ₜ[ℂ] (D).alcoveVector) ≠ 0) :
    E₈.probeValue k (W i) 0 = 0 := by
  by_cases he : k = 2
  · by_contra hn
    have r := hd he a ha W d e i hi hn
    have sq := squareGap hk h hz he (hd he)
    exact hn (h.adjoint_top_vanish_of (K) a (D) ha rfl r sq (hz a) W d e i hi)
  exact h.adjoint_top_vanish (K) a (D) ha rfl
    (adjoint_retract (k := k) (by omega)) (hz a) W d e i hi

theorem adjoint_product_support (a : L) :
    simpleSupport h.survivingSupport (h.projected a (h.dimension_nonzero a) ⊗ (B)) :=
  h.surviving_adjoint_support_of (K) a (D) rfl (hz a) (top_vanish hk h hz hd a)

end CatLib.WZW.TypeE8
