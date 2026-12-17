/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:07:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GeneratedDuals

/-! # Framing and the opposite exact pairing on a generated boundary -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Alexander
open CategoryTheory MonoidalCategory BraidedCategory BraidPadding ArtinBraid FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (r : RibbonStructure C) {T : C}

variable {X Y Z D E : C} {U V W : Word C}

namespace Operator
variable {r} {A : Operator r X} {B : Operator r Y} {F : Operator r Z} {G : Operator r D}

theorem Pair.move_twist {a : ExactPairing X Y} (h : Pair A B a)
    (ht : Good A A (r.θ.hom.app X)) : Good B B (r.θ.hom.app Y) := by
  let u : X ⟶ X := r.θ.hom.app X
  let v : Y ⟶ Y := r.θ.hom.app Y
  let e := rightDualIso a (RightRigidCategory.rightDual X).exact
  have ev : e.hom ▷ X ≫ ε_ X (Xᘁ) = a.evaluation' := rightDualIso_evaluation _ _
  have hv : v ≫ e.hom = e.hom ≫ r.θ.hom.app (Xᘁ : C) := (r.θ.hom.naturality e.hom).symm
  have hh : v ▷ X ≫ a.evaluation' = Y ◁ u ≫ a.evaluation' := by
    have hm := rightAdjointMate_comp_evaluation u
    rw [show uᘁ = r.θ.hom.app (Xᘁ : C) from r.ribbon X] at hm
    erw [← ev,← comp_whiskerRight_assoc,hv,comp_whiskerRight,Category.assoc,
      hm,whisker_exchange_assoc]
  have t := h.right ((ht.whiskerLeft B).comp h.2)
  let l := @tensorRightHomEquiv C _ _ Y X Y (𝟙_ C) a
  change Good B ((unit r).pair B) (l (Y ◁ u ≫ a.evaluation')) at t
  have he : l (v ▷ X ≫ a.evaluation') = v ≫ (λ_ Y).inv := by
    apply l.symm.injective
    rw [Equiv.symm_apply_apply]
    dsimp only [l,tensorRightHomEquiv,Equiv.coe_fn_symm_mk]
    monoidal
  rw [← hh,he] at t
  have ht := t.comp (Operator.left B).1
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id] at ht
  exact ht

theorem Generated.framing (h : Generated A) : Good A A (r.θ.hom.app X) := by
  induction h with
  | unit => rw [twist_tensorUnit]; exact identity _
  | pos X => exact output_good (Framed.framing r (.atom X))
  | pair a b ha hb =>
    rw [r.tensor]
    have l := a.both b
    exact l.1.1.comp (l.2.1.comp (ha.tensor hb)) |> fun t => by
      simpa only [doubleBraiding,Iso.trans_hom,Category.assoc] using t
  | @change X Y A h e ih =>
    have he := (change_good A e).1.comp (ih.comp (change_good A e).2)
    have ht : e.hom ≫ r.θ.hom.app X = r.θ.hom.app Y ≫ e.hom := r.θ.hom.naturality e.hom
    rw [← Category.assoc,ht,Category.assoc,Iso.hom_inv_id,Category.comp_id] at he
    exact he
  | dual _ a _ ih => exact a.move_twist ih

theorem Generated.unframe (h : Generated A) : Good A A (r.θ.inv.app X) := by
  let t := twist r X
  have ht (n : ℕ) : Good A A (t^n).asIso.hom := by
    induction n with
    | zero => rw [pow_zero]; exact identity _
    | succ n ih => rw [pow_succ,Aut.mul_asIso,Iso.trans_hom]; exact h.framing.comp ih
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (twist_torsion r X)
  cases n with
  | zero => omega
  | succ n =>
    have e : t^n = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact he)
    have h' := ht n
    rw [e] at h'
    exact h'

end Operator

end CatLib.Frobenius.Alexander
