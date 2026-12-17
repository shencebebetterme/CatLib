/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:16:35 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairFour
public import CatLib.FusionCategory.ModularHeight.IsingPairBoson

/-! # The four local branches of a pair of Ising categories -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight.PairData
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts algebra commutative fusion rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2800
variable {Z : Witt.Model ℂ} (P : PairData Z)

def rows : Fin 4 → Z.C := ![P.A, P.S, P.f ⊞ P.g, P.S]

/-- The two odd branches split from the fixed spin and have identical
underlying objects. The unit and fermion have complementary two-term rows. -/
theorem labels : IsPointedTensorCategory (C := P.Q.C) ∧
    ∃ e : Fin 4 ≃ SimpleClass (LocalModules P.A),
      (∀ i, Nonempty ((e i).rep.obj.A ≅ P.rows i)) ∧
      ∀ i, P.localRibbon.θ.hom.app (e i).rep = fourTwist i • 𝟙 (e i).rep := by
  let := FusionCategory.simpleUnit (C := LocalModules P.A) ℂ
  let := P.invertible_fermion.simple
  obtain ⟨b,d,ne,⟨eb⟩,⟨ed⟩⟩ := P.spin_pair
  let a := SimpleClass.of (𝟙_ (LocalModules P.A))
  let c := SimpleClass.of P.fermion
  let ea : a.rep.obj.A ≅ P.A := (LocalModules.forget P.A).mapIso
    (SimpleClass.repOfIso (𝟙_ (LocalModules P.A)))
  let ec : c.rep.obj.A ≅ P.f ⊞ P.g :=
    (LocalModules.forget P.A).mapIso (SimpleClass.repOfIso P.fermion) ≪≫ P.fermionIso
  have ha := P.local_twist a.rep (twist_iso ea
    (show P.r.θ.hom.app P.A = (1 : ℂ) • 𝟙 P.A by
      rw [P.positive.twist_eq_id P.connected, one_smul]))
  have hb := P.local_twist b.rep (twist_iso eb P.spin)
  have hc := P.local_twist c.rep (twist_iso ec (twist_biprod
    (fermion_twist P.positive P.hf) (fermion_twist P.positive P.hg)))
  have hd := P.local_twist d.rep (twist_iso ed P.spin)
  obtain ⟨pt,e,he,ht⟩ := four_labels P.localRibbon P.local_dim a b c d ne ha hb hc hd
  refine ⟨pt,e,?_,ht⟩
  intro i
  rw [he]
  fin_cases i
  · exact ⟨ea⟩
  · exact ⟨eb⟩
  · exact ⟨ec⟩
  · exact ⟨ed⟩

end CatLib.ModularHeight.PairData
