/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:38:45 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SuperTannakian
public import CatLib.TensorCategory.Tannaka.SuperDescent

/-! # Pullback of a super fiber functor along a braided tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open Tannaka Functor.LaxMonoidal

variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C]

/-- Precompose the grading by a strong tensor functor. -/
def Tannaka.pullAut (J : C ⥤ D) [J.Monoidal]
    {F : D ⥤ ModuleCat.{u} k} [F.Monoidal] (z : TensorAut F) : TensorAut (J ⋙ F) := by
  let q : F ⟶ F := z.asIso.hom.hom
  let : q.IsMonoidal := z.asIso.hom.isMonoidal
  exact asTensorAut (Functor.whiskerLeft J q)

variable [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [SymmetricCategory C] [SymmetricCategory D]

/-- Pull back a super fiber functor. No assumption on the image of
the grading as a transformation of the source category is needed. -/
theorem IsSuperTannakian.pullback (h : IsSuperTannakian k D)
    (J : C ⥤ D) [J.Braided] [J.Linear k] [J.Faithful] [PreservesFiniteLimits J]
    [PreservesFiniteColimits J] : IsSuperTannakian k C := by
  obtain ⟨F,m,z,hF⟩ := h
  let := hF.linear
  let := hF.faithful
  let := hF.preservesFiniteLimits
  let := hF.preservesFiniteColimits
  refine ⟨J ⋙ F,inferInstance,pullAut J z,⟨⟨inferInstance,inferInstance,
    inferInstance,inferInstance,fun X => hF.finite (J.obj X)⟩,?_,?_⟩⟩
  · apply Aut.ext
    apply Iso.ext
    apply LaxMonoidalFunctor.hom_ext
    apply NatTrans.ext
    funext X
    exact congrArg (fun g : TensorAut F => g.asIso.hom.hom.app (J.obj X)) hF.square
  · intro X Y
    rw [comp_μ,Functor.comp_map,Category.assoc,← F.map_comp,Functor.LaxBraided.braided,
      F.map_comp,← Category.assoc,hF.braided,comp_μ,Category.assoc]
    rfl

end CatLib
