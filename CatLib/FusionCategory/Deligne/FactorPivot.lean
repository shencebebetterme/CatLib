/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:38:10 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.FactorEquivalence
public import CatLib.FusionCategory.FusionChannels.TensorRecognition

/-! # The spherical pivot of an exact product with unique pivotal structure -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory fusionProductCategory
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A B C : Type (u+1)} [CategoryTheory.Category.{u} A] [CategoryTheory.Category.{u} B]
    [CategoryTheory.Category.{u} C] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    {S T : ClosedSimpleClasses k C}
set_option backward.isDefEq.respectTransparency false

open FusionCenter

theorem PivotalStructure.restrict_injective {X Y : Type*} [Category* X] [Category* Y]
    [MonoidalCategory X] [MonoidalCategory Y] [RightRigidCategory X] [RightRigidCategory Y]
    (F : X ⥤ Y) [F.Monoidal] [F.IsEquivalence] :
    Function.Injective (PivotalStructure.restrict F) := by
  intro p q h
  have w : p.iso = q.iso := by
    apply Iso.ext
    apply NatTrans.ext
    funext y
    let e := F.objObjPreimageIso y
    apply (cancel_epi e.hom).mp
    change (𝟭 Y).map e.hom ≫ _ = (𝟭 Y).map e.hom ≫ _
    rw [p.iso.hom.naturality,q.iso.hom.naturality,← p.restrict_component F,
      ← q.restrict_component F,h]
  cases p
  cases q
  cases w
  rfl

/-- The equivalence with the Deligne product preserves the unique pivot.
Its restrictions to both factors give their specified pivots when unique. -/
theorem ClosedSimpleClasses.ExactFactorization.sphericalModels
    (h : S.ExactFactorization T) (p : PivotalStructure C) (hp : p.IsSpherical)
    [Subsingleton (PivotalStructure C)]
    (f : S.Category ≌ A) (g : T.Category ≌ B)
    [f.functor.Linear k] [g.functor.Linear k] [f.functor.Monoidal] [g.functor.Monoidal] :
    Subsingleton (PivotalStructure (FusionProduct k A B)) ∧
      ∃ q : PivotalStructure (FusionProduct k A B), q.IsSpherical ∧ PivotallyEquivalent k q p := by
  obtain ⟨e,lin,⟨m⟩,_⟩ := h.withModels f g
  let : e.inverse.Monoidal := e.inverseMonoidal
  refine ⟨⟨fun x y => PivotalStructure.restrict_injective e.inverse (Subsingleton.elim _ _)⟩,
    p.restrict e.functor,hp.restrict e.functor,e,lin,m,p.restrict_component e.functor⟩

end CatLib
