/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:07:55 +08:00
-/
module

public import CatLib.FusionCategory.Center.SelfDuality
public import CatLib.FusionCategory.Witt.SimplePairs

/-! # Central Grothendieck classes when both center factors have self-dual simples -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

omit [CharZero k] in
theorem dual_fixed_image {D : Type*} [Category* D] [FusionCategory k D]
    (H : D ⥤ C) [H.Monoidal] (i : SimpleClass D) (h : fusionDualClass k i = i) :
    (dualHom k (of (H.obj i.rep))).unop = of (H.obj i.rep) := by
  rw [dualHom_of,MulOpposite.unop_op]
  let e : (fusionDualClass k i).rep ≅ (i.repᘁ : D) :=
    @SimpleClass.repOfIso _ _ _ _ (simple_rightDual k i.rep)
  let d : H.obj (i.repᘁ : D) ≅ (H.obj i.rep)ᘁ :=
    rightDualIso (mapExactPairing H i.rep (i.repᘁ)) HasRightDual.exact
  exact of_iso (d.symm ≪≫ H.mapIso (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep h)))

theorem Product.central_self_dual {X Y : Model k} (p : Product X Y (center k C))
    (hx : ∀ i : SimpleClass X.C, fusionDualClass k i = i)
    (hy : ∀ i : SimpleClass Y.C, fusionDualClass k i = i)
    (z : GrothendieckRing C) (hz : ∀ i : SimpleClass C, of i.rep * z = z * of i.rep) :
    (dualHom k z).unop = z := by
  apply dual_fixed_of_central k _ z hz
  intro i
  obtain ⟨⟨a,b⟩,rfl⟩ := p.simplePairs.1.surjective i
  let H := Center.forget C
  let F := (show X.C ⥤ Center C from p.F)
  let G := (show Y.C ⥤ Center C from p.G)
  let : F.Braided := p.brF
  let : G.Braided := p.brG
  have e := H.mapIso (p.simplePairs.2 a b)
  erw [of_iso e]
  change (dualHom k (of ((F.obj a.rep).1 ⊗ (G.obj b.rep).1))).unop = of ((F.obj a.rep).1 ⊗ (G.obj b.rep).1)
  rw [of_tensor,map_mul,MulOpposite.unop_mul]
  have f := dual_fixed_image (k:=k) (F ⋙ H) a (hx a)
  have g := dual_fixed_image (k:=k) (G ⋙ H) b (hy b)
  erw [f,g,←of_tensor]
  exact (of_iso ((G.obj b.rep).2.β (F.obj a.rep).1)).trans (of_tensor _ _)

end CatLib.Witt
