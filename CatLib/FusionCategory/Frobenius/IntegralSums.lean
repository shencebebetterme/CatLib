/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 07:18:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftClosure
public import CatLib.FusionCategory.Frobenius.BlockDescent
public import CatLib.FusionCategory.Frobenius.WordSums

/-! # Transporting chosen integral sums across a presentation

The source object realizing the sum need only occur among the marked
objects. The chosen biproduct in the target can remain unmarked.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits
open scoped NNReal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {D E : Type*} [Category* D] [Category* E]
    [FusionCategory k D] [FusionCategory k E] {Word : E → Prop} {s : WordMoves Word}
    {F : D ⥤ E} [F.Monoidal] [F.Additive] {p : PivotalStructure D} {w : AbsoluteValue k ℝ≥0}
    (n : SourceNorm p w) (a : IntegralPresentation F s n.r)

def SourceNorm.HasSums : Prop :=
  ∀ {m : ℕ} (U : Fin m → D), ∃ A, ∃ e : A ≅ ⨁ U,
    (∀ j, n.r (biproduct.ι U j ≫ e.inv) ≤ 1) ∧ ∀ j, n.r (e.hom ≫ biproduct.π U j) ≤ 1

namespace IntegralPresentation

def Covers : Prop := ∀ A : D, ∃ X, ∃ hx : Word X, a.src hx = A

theorem wordSums (hs : n.HasSums) (hc : Covers n a)
    {r : PivotalStructure E} (t : WordCoordinates (closure n a) r w) :
    t.norm.HasWordSums := by
  intro m U h
  let V j := a.src (h j)
  obtain ⟨A,e,hi,hp⟩ := hs V
  obtain ⟨X,hx,rfl⟩ := hc A
  let b : ∀ j, (F.obj ∘ V) j ≅ U j := fun j => a.iso (h j)
  let d : X ≅ ⨁ U :=
    (a.iso hx).symm ≪≫ F.mapIso e ≪≫ F.mapBiproduct V ≪≫ biproduct.mapIso b
  refine ⟨X,hx,d,fun j => t.norm_good ?_,fun j => t.norm_good ?_⟩
  · refine ⟨h j,hx,biproduct.ι V j ≫ e.inv,hi j,?_⟩
    simp only [d,Iso.trans_inv,Iso.symm_inv,biproduct.mapIso,Functor.mapIso_inv,
      Functor.mapBiproduct_inv,Functor.map_comp]
    simp only [Category.assoc,biproduct.ι_map_assoc,biproduct.ι_desc_assoc,
      b,Iso.hom_inv_id,Iso.hom_inv_id_assoc,Category.comp_id]
  · refine ⟨hx,h j,e.hom ≫ biproduct.π V j,hp j,?_⟩
    simp only [d,Iso.trans_hom,Iso.symm_hom,biproduct.mapIso,Functor.mapIso_hom,
      Functor.mapBiproduct_hom,Functor.map_comp]
    simp only [Category.assoc,biproduct.map_π_assoc,
      b,Iso.hom_inv_id,Iso.hom_inv_id_assoc,Category.comp_id]
    erw [biproduct.lift_π]

end IntegralPresentation
end CatLib.Frobenius
