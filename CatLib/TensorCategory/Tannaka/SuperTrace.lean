/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:45:46 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.PairingTrace
public import CatLib.TensorCategory.Tannaka.Super
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Pivotal.PivotalDimension

/-! # Superdimension from a super fiber functor

Closing the symmetric crossing of `X` with its dual computes
`dim(X) = tr(z_X) = dim F(X)₀ − dim F(X)₁`. This uses the exact pairing
transported by the fiber functor, with no choice of dual bases.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal FusionCenter
set_option backward.isDefEq.respectTransparency false

/-- On a tensor invariant under `p ⊗ q`, the Koszul sign acts as `p ⊗ 1`. -/
theorem Parity.comp_sign_of_invariant (k : Type*) [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X Y U : C} (p : X ⟶ X) (q : Y ⟶ Y)
    (hp : p ≫ p = 𝟙 X) (hq : q ≫ q = 𝟙 Y) (c : U ⟶ X ⊗ Y) (hc : c ≫ (p ⊗ₘ q) = c) :
    c ≫ sign k p q = c ≫ p ▷ Y := by
  have eq : c ≫ (odd k p ⊗ₘ q) = c ≫ (p ≫ odd k p) ▷ Y := by
    calc
      _ = (c ≫ (p ⊗ₘ q)) ≫ (odd k p ⊗ₘ q) := by rw [hc]
      _ = _ := by rw [Category.assoc, tensorHom_comp_tensorHom, hq, tensorHom_id]
  have e : even k p + p ≫ odd k p = p := by
    rw [even, odd, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, hp, ← smul_add,
      show 𝟙 X + p + (p - 𝟙 X) = p + p by abel, ← two_smul k, inv_smul_smul₀ (NeZero.ne (2 : k))]
  rw [sign, Preadditive.comp_add, eq, tensorHom_id, ← Preadditive.comp_add,
    ← MonoidalPreadditive.add_whiskerRight, e]

namespace Tannaka

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A tensor natural endomorphism preserves every coevaluation transported by `F`. -/
theorem invariant_coevaluation {F : C ⥤ D} [F.Monoidal] (a : F ⟶ F) [ha : NatTrans.IsMonoidal a]
    (X Y : C) [ExactPairing X Y] :
    letI := mapExactPairing F X Y
    η_ (F.obj X) (F.obj Y) ≫ (a.app X ⊗ₘ a.app Y) = η_ (F.obj X) (F.obj Y) := by
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ _ = ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  apply (cancel_mono (μ F X Y)).mp
  rw [Category.assoc, ← ha.tensor]
  simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.δ_μ,
    Category.comp_id, a.naturality]
  rw [← Category.assoc, ha.unit]

namespace IsSuperFiberFunctor
universe w u v
variable {k : Type w} [Field k] [NeZero (2 : k)] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [SymmetricCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]
  {z : TensorAut F} (h : IsSuperFiberFunctor F z)

include h in
/-- The dimension for the identity ribbon twist is the trace of parity. -/
theorem pivotalDimension_eq_trace (X : C) :
    pivotalDimension k (symmetricRibbon C).toBraidingTwist.toPivotal X =
      LinearMap.trace k (F.obj X) (z.asIso.hom.hom.app X).hom := by
  let := h.linear
  let := h.finite X
  let Y := (Xᘁ : C)
  let r := symmetricRibbon C
  let d := pivotalDimension k r.toBraidingTwist.toPivotal X
  have e := (TensorCategory.unitEndEquiv C k).apply_symm_apply (r.toBraidingTwist.toPivotal.dim X)
  change algebraMap k (End (𝟙_ C)) d = r.toBraidingTwist.toPivotal.dim X at e
  rw [Algebra.algebraMap_eq_smul_one] at e
  have cl := (congrArg End.asHom e).trans (r.pivotalDimension_eq_closure X)
  change d • 𝟙 (𝟙_ C) = η_ X Y ≫ (𝟙 X) ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y at cl
  rw [id_whiskerRight, Category.id_comp] at cl
  let a : F ⟶ F := z.asIso.hom.hom
  let : NatTrans.IsMonoidal a := z.asIso.hom.isMonoidal
  let := mapExactPairing F X Y
  have cup := Parity.comp_sign_of_invariant k (a.app X) (a.app Y)
    (h.square_app X) (h.square_app Y) (η_ (F.obj X) (F.obj Y)) (invariant_coevaluation a X Y)
  have bra : μ F X Y ≫ F.map (β_ X Y).hom =
      (Parity.sign k (a.app X) (a.app Y) ≫ (β_ (F.obj X) (F.obj Y)).hom) ≫ μ F Y X :=
    h.braided X Y
  have eq : η_ (F.obj X) (F.obj Y) ≫ a.app X ▷ F.obj Y ≫
      (β_ (F.obj X) (F.obj Y)).hom ≫ ε_ (F.obj X) (F.obj Y) =
      d • 𝟙 (𝟙_ (ModuleCat k)) := by
    rw [← Category.assoc, ← cup]
    change ((ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ Parity.sign k (a.app X) (a.app Y)) ≫
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
    rw [Category.assoc, ← Category.assoc (Parity.sign k _ _), ← Category.assoc (_ ≫ _) (μ F Y X),
      ← bra]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc, ← cl,
      F.map_smul, F.map_id, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
      Functor.Monoidal.ε_η]
  change d = LinearMap.trace k (F.obj X) (a.app X).hom
  rw [linearTrace_pairing (F.obj X) (F.obj Y), eq]
  change d = d * 1
  exact (mul_one _).symm

end IsSuperFiberFunctor
end Tannaka
end CatLib
