/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:27:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeComposition
public import CatLib.CategoryTheory.Abelian.DelignePairLift
public import CatLib.CategoryTheory.Abelian.DeligneRecognition
public import CatLib.CategoryTheory.Abelian.DeligneFunctor

/-! # Exterior product of a coefficient with a right exact functor -/

@[expose] public section
noncomputable section
namespace CatLib.RexExterior
open CategoryTheory Limits
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {C M N E A : Type*} [Category.{v} A]
    [Category.{v} C] [Category.{v} M] [Category.{v} N] [Category.{v} E]
    [Abelian C] [Linear k C] [Abelian M] [Linear k M]
    [Abelian A] [Linear k A] [FiniteAbelianCategory k A]
    [Abelian N] [Linear k N] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
    (G : E ≌ RightExactLinearFunctor k A M)
local notation "J" => T.tensor.obj
local notation "R" => RightExactLinearFunctor k A N
open ProjectiveEvaluation

/-- The pair (X,F) acts by a ↦ X ⊠ F(a). -/
def exterior : C × E ⥤ R where
  obj p := ⟨(G.functor.obj p.2).obj ⋙ Prod.sectR p.1 M ⋙ (J),
    rightExactLinear_comp k N (G.functor.obj p.2).property (T.tensor.property.2 p.1)⟩
  map {p q} f := ObjectProperty.homMk {
    app a := (J).map (f.1 ×ₘ (G.functor.map f.2).hom.app a)
    naturality := by
      intro a b g
      change (J).map (𝟙 _ ×ₘ _) ≫ (J).map _ = (J).map _ ≫ (J).map (𝟙 _ ×ₘ _)
      rw [← (J).map_comp,← (J).map_comp]
      congr 1
      ext
      · simp
      · exact (G.functor.map f.2).hom.naturality g }
  map_id p := by
    apply ObjectProperty.hom_ext
    ext a
    change (J).map (𝟙 p.1 ×ₘ (G.functor.map (𝟙 p.2)).hom.app a) = 𝟙 _
    rw [G.functor.map_id]
    exact (J).map_id _
  map_comp {p q r} f g := by
    apply ObjectProperty.hom_ext
    ext a
    change (J).map ((f.1 ≫ g.1) ×ₘ (G.functor.map (f.2 ≫ g.2)).hom.app a) =
      (J).map (f.1 ×ₘ (G.functor.map f.2).hom.app a) ≫ (J).map (g.1 ×ₘ (G.functor.map g.2).hom.app a)
    rw [G.functor.map_comp,← (J).map_comp]
    rfl

theorem pointwise (F : E ⥤ R)
    (w : ∀ a : A, rightExactLinear k E N (F ⋙ ev k N a)) :
    letI := abelian k A N
    rightExactLinear k E (R) F := by
  let := abelian k A N
  let V := (rightExactLinear k A N).ι
  have : PreservesFiniteColimits (F ⋙ V) :=
    preservesFiniteColimits_of_evaluation _ fun a => (w a).1
  refine ⟨preservesFiniteColimits_of_reflects_of_preserves F V,⟨?_⟩⟩
  intro X Y f r
  apply ObjectProperty.hom_ext
  ext a
  exact (w a).2.map_smul f r

variable [G.functor.Linear k]

def pairing :
    letI := abelian k A N
    RightExactBilinearFunctor k C E (R) := by
  let := abelian k A N
  let := abelian k A M
  refine ⟨exterior T G,fun q => pointwise _ ?_,fun X => pointwise _ ?_⟩
  · intro a
    refine rightExactLinear_of_iso (T.tensor.property.1 ((G.functor.obj q).obj.obj a)) ?_
    refine NatIso.ofComponents (fun X => Iso.refl _) ?_
    intro X Y f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    change _ = (J).map (f ×ₘ (G.functor.map (𝟙 q)).hom.app a)
    rw [G.functor.map_id]
    rfl
  · intro a
    have r : rightExactLinear k E M (G.functor ⋙ ev k M a) :=
      ⟨inferInstanceAs (PreservesFiniteColimits (G.functor ⋙ ev k M a)),inferInstance⟩
    exact rightExactLinear_comp k N (F := G.functor ⋙ ev k M a)
      (G := Prod.sectR X M ⋙ (J)) r (T.tensor.property.2 X)

end CatLib.RexExterior
