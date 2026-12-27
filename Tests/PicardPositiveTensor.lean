/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:49:45 +08:00
-/
import CatLib.FusionCategory.Morita.PicardPositiveCoherence

/-! # Relative Picard products without a nondegeneracy hypothesis -/

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule

noncomputable section

universe u z

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (M N : PicardModule k C) :
    IsModuleProduct.{u,z} (positiveProduct.{u,z} M N) :=
  positiveProduct_isModuleProduct.{u,z} M N

attribute [local instance] positiveMonoidal toBrauerPicardMonoidal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {M N Q L R Y : PicardModule k C}

example : IsCategoricalGroup (PicardModule k C) := positiveCategoricalGroup k C
example : (toBrauerPicard k C).Faithful := inferInstance
example : (toBrauerPicard k C).Monoidal := inferInstance

/-- Given three compatible sides of a tetrahedron, complete it with a fourth
compatible pairing and a balanced reassociation. -/
example {T : PositivePairing M N L} {U : PositivePairing L Q Y} {V : PositivePairing N Q R}
    (hT : IsModuleProduct.{u,u+1} T) (hU : IsModuleProduct.{u,u+1} U)
    (hV : IsModuleProduct.{u,u+1} V) :
    ∃ W : PositivePairing M R Y, IsModuleProduct.{u,u+1} W ∧
      ∃ e : T.tensor.obj.tripleLeft U.tensor.obj ≅ V.tensor.obj.tripleRight W.tensor.obj,
        BalancedBifunctor.IsReassociation T.outer U.outer V.outer W.outer e := by
  let a := (α_ M N Q).hom ≫ M ◁ hV.toHom
  let b := hT.toHom ▷ Q ≫ hU.toHom
  obtain ⟨W,hW,hw⟩ := IsModuleProduct.toHom_surjective (inv a ≫ b)
  refine ⟨W,hW,(hT.reassociation_iff hU hV hW).mpr ?_⟩
  rw [hw, ← Category.assoc]
  exact (IsIso.hom_inv_id_assoc a b).symm

end
