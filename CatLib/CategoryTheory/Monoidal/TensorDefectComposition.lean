/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorDefect

/-! # Scalar tensor defects under composition and whiskering -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive D] [Linear k D] {F H : C ⥤ D} {X Y : C} {a b : kˣ}

theorem scalar_app_of_iso {e f : F ≅ H} (h : f.hom.app X = (a : k) • e.hom.app X)
    (i : Y ≅ X) : f.hom.app Y = (a : k) • e.hom.app Y := by
  apply (cancel_mono (H.map i.hom)).mp
  rw [← f.hom.naturality,h,Linear.comp_smul,Linear.smul_comp,e.hom.naturality]

namespace TensorDefect
variable [MonoidalCategory C] [MonoidalCategory D] [F.Monoidal] [H.Monoidal] {e : F ≅ H}

/-- A nonzero tensor product determines its scalar defect uniquely. -/
theorem scalar_unique (h : TensorDefect e X Y a) (h' : TensorDefect e X Y b)
    (nz : 𝟙 (H.obj (X ⊗ Y)) ≠ 0) : a = b := by
  let t := (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ H X Y
  have nt : t ≠ 0 := fun z => nz (by simpa only [z, Limits.comp_zero] using (IsIso.inv_hom_id t).symm)
  exact Units.ext (smul_left_injective k nt (h.symm.trans h'))

theorem one (e : F ≅ H) [e.hom.IsMonoidal] (X Y : C) : TensorDefect e X Y (1 : kˣ) := by
  rw [TensorDefect,Units.val_one,one_smul,NatTrans.IsMonoidal.tensor (τ := e.hom)]

theorem trans {J : C ⥤ D} [J.Monoidal] {f : H ≅ J}
    (h : TensorDefect e X Y a) (h' : TensorDefect f X Y b) :
    TensorDefect (e ≪≫ f) X Y (a*b) := by
  unfold TensorDefect at *
  simp only [Iso.trans_hom,NatTrans.comp_app]
  rw [← Category.assoc,h,Linear.smul_comp,Category.assoc,h',Linear.comp_smul,
    smul_smul,tensorHom_comp_tensorHom_assoc,Units.val_mul]

variable [MonoidalCategory E]

theorem whiskerLeft (P : E ⥤ C) [P.Monoidal] {U V : E}
    (h : TensorDefect e (P.obj U) (P.obj V) a) :
    TensorDefect (Functor.isoWhiskerLeft P e) U V a := by
  unfold TensorDefect at *
  simp only [comp_μ,Functor.isoWhiskerLeft_hom,Functor.whiskerLeft_app]
  rw [Category.assoc,e.hom.naturality,← Category.assoc,h,Linear.smul_comp,Category.assoc]

theorem whiskerRight [Preadditive E] [Linear k E] (P : D ⥤ E) [P.Monoidal] [P.Linear k]
    (h : TensorDefect e X Y a) : TensorDefect (Functor.isoWhiskerRight e P) X Y a := by
  unfold TensorDefect at *
  simp only [comp_μ,Functor.isoWhiskerRight_hom,Functor.whiskerRight_app]
  rw [Category.assoc,← P.map_comp,h,P.map_smul,Linear.comp_smul,P.map_comp,
    ← Category.assoc,← μ_natural,Category.assoc]

end TensorDefect
end CatLib
