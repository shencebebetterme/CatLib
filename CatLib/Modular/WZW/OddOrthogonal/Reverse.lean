/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:23:44 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Skein
public import CatLib.FusionCategory.Fermionic.Translation
public import CatLib.FusionCategory.SuperWitt.Reverse
public import CatLib.FusionCategory.Frobenius.ReverseProductTwist

/-! # Reflection of a vector tower across its transparent fermion -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink Fermionic
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {B : SuperWitt.Model ℂ} {r : RibbonStructure B.C}
local notation "L" => SimpleClass B.C
local notation "T" => twistScalar ℂ r
variable {n : ℕ} {x : SimpleClass B.C} {q D : ℂ}

def reverseRibbon (r : RibbonStructure B.C) : RibbonStructure B.reverse.C :=
  ⟨@Frobenius.FullFiber.reverseTwist B.C _ _ inferInstance r.toBraidingTwist, by
    intro V
    change rightAdjointMate (r.θ.inv.app V) = r.θ.inv.app (Vᘁ)
    apply (cancel_mono (r.θ.hom.app (Vᘁ))).mp
    erw [Iso.inv_hom_id_app, ← r.ribbon, ← comp_rightAdjointMate,
      Iso.hom_inv_id_app, rightAdjointMate_id]
    rfl⟩

theorem reverse_twist {r : RibbonStructure B.C} {V : B.C} {a : ℂ}
    (ha : r.θ.hom.app V = a • 𝟙 V) (nz : a ≠ 0) :
    (reverseRibbon (B := B) r).θ.hom.app V = a⁻¹ • 𝟙 V := by
  change r.θ.inv.app V = _
  apply (cancel_epi (r.θ.hom.app V)).mp
  erw [Iso.hom_inv_id_app, ha, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    smul_inv_smul₀ nz]
  rfl

theorem reverse_positive {r : RibbonStructure B.C} (hr : PositiveRibbon r) :
    PositiveRibbon (reverseRibbon (B := B) r) := by
  let := FusionCategory.simpleUnit (C := B.C) ℂ
  intro i
  rw [← ribbonTrace_id_eq_ribbonSimpleDimension]
  have h := scalar_twist_closure (C := B.reverse.C) (reverseRibbon (B := B) r)
    i.rep (i.repᘁ : B.C) (reverse_twist (B := B) (twistScalar_smul_id ℂ r i).symm
      (Vafa.twistUnit ℂ r i).ne_zero)
  exact smul_left_injective ℂ (id_nonzero (𝟙_ B.C)) (h.symm.trans (hr.reverse_closure i))


theorem reverse_scalar (r : RibbonStructure B.C) (i : L) :
    twistScalar ℂ (reverseRibbon (B:=B) r) i = (twistScalar ℂ r i)⁻¹ :=
  smul_left_injective ℂ (id_nonzero i.rep) ((twistScalar_smul_id ℂ (reverseRibbon (B:=B) r) i).trans
    (reverse_twist (B:=B) (twistScalar_smul_id ℂ r i).symm (Phases.nz r i)))

namespace Reflection

variable (S : Sector r)

theorem flip_first (i j : L) :
    fusionMultiplicity ℂ j.rep (S.flip x).rep i.rep =
      fusionMultiplicity ℂ (S.flip j).rep x.rep i.rep := by
  let e := whiskerLeftIso j.rep (S.rep x) ≪≫ (α_ j.rep S.f.rep x.rep).symm ≪≫
    whiskerRightIso (β_ j.rep S.f.rep) x.rep ≪≫ whiskerRightIso (S.rep j).symm x.rep
  exact (Linear.homCongr ℂ (Iso.refl i.rep) e).finrank_eq

theorem flip_last (i j : L) :
    fusionMultiplicity ℂ j.rep (S.flip x).rep i.rep =
      fusionMultiplicity ℂ j.rep x.rep (S.flip i).rep := by
  rw [flip_first (B:=B)]
  let F := tensorLeft S.f.rep
  let e := S.fermion.square.some
  let : F.IsEquivalence := (tensorLeftEquivalenceOfInverse e e).isEquivalence_functor
  let u := (S.rep (S.flip i)).symm ≪≫ eqToIso (congrArg SimpleClass.rep (S.twice i))
  let v := whiskerRightIso (S.rep j) x.rep ≪≫ α_ _ _ _
  let a := LinearEquiv.ofBijective (F.mapLinearMap ℂ)
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective (S.flip i).rep (j.rep ⊗ x.rep))
  exact (Linear.homCongr ℂ u.symm v).finrank_eq.trans a.finrank_eq.symm

def atDepth (m : ℕ) : Equiv.Perm L :=
  if m%2 = 0 then Equiv.refl _ else S.flip

theorem edge (m : ℕ) (i j : L) : Edge (S.flip x).rep j i ↔
    Edge x.rep (atDepth (B:=B) S m j) (atDepth (B:=B) S (m+1) i) := by
  have h (a b c : L) : Edge b.rep a c ↔ 0 < fusionMultiplicity ℂ a.rep b.rep c.rep := occurs_iff
  rw [h,h]
  by_cases z : m%2 = 0
  · simp only [atDepth,z,ite_true,show (m+1)%2 ≠ 0 by omega,ite_false,Equiv.refl_apply,
      flip_last (B:=B)]
  simp only [atDepth,z,ite_false,show (m+1)%2 = 0 by omega,ite_true,Equiv.refl_apply,flip_first (B:=B)]

theorem twist_ratio (m : ℕ) (i j : L) (z : ℂ)
    (h : T (atDepth (B:=B) S (m+1) i) = T (atDepth (B:=B) S m j) * 1 * z) :
    (T i)⁻¹ = (T j)⁻¹ * (-1) * z⁻¹ := by
  suffices T i = -(T j * z) by rw [this,inv_neg,mul_inv]; ring
  by_cases e : m%2 = 0
  · simp only [atDepth,e,ite_true,show (m+1)%2 ≠ 0 by omega,ite_false,Equiv.refl_apply,
      S.twist,mul_one] at h
    exact neg_eq_iff_eq_neg.mp h
  simp only [atDepth,e,ite_false,show (m+1)%2 = 0 by omega,ite_true,Equiv.refl_apply,
    S.twist,mul_one,neg_mul] at h
  exact h

variable (V : VectorData n x r q D (q^2) 1)

/-- The vector in the reflected category is the old vector tensored with
the transparent fermion. Only the odd depths need to be relabeled. -/
def reflected : VectorData (C:=B.reverse.C) n (S.flip x) (reverseRibbon (B:=B) r) q D ((q^2)⁻¹) (-1) where
  rank := V.rank
  shape m := (atDepth (B:=B) S m).trans (V.shape m)
  even d := by
    rw [V.even]
    simp [atDepth]
  unit := V.unit
  edge m j i := (edge (B:=B) S m i j).trans (V.edge _ _ _)
  returns := by
    rw [edge (B:=B) S 1]
    change Edge x.rep (S.flip (S.flip x)) _
    rw [S.twice]
    exact V.returns
  mult j i := (flip_first (B:=B) S i j).le.trans (V.mult _ _)
  periodic m := by
    rw [V.periodic]
    simp only [atDepth,show (m+2)%2 = m%2 by omega]
  root := V.root.inv
  direction := .inr rfl
  sign := by
    have e := V.sign
    rw [one_mul] at e
    rw [inv_pow,e,Complex.inv_I]
    ring
  phase m j i u h := by
    rw [reverse_scalar,reverse_scalar,inv_zpow]
    exact twist_ratio (B:=B) S m i j _ (V.phase m _ _ u h)
  dim := by
    let := SimpleClass.fintype ℂ B.C
    rw [reverse_positive (B:=B) S.positive,← S.positive (S.flip x),S.dimension]
    exact V.dim
  loop := V.loop
  norm := V.norm
  nontrivial := V.nontrivial

include S V in
theorem equivalence :
    ∃ F : B.C ≌ B.reverse.C, F.functor.Linear ℂ ∧ Nonempty F.functor.Braided :=
  V.recognition (reflected (B:=B) S V)

end Reflection
end CatLib.WZW.OrthogonalDiagram
