/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:28:20 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.SlotVertex
public import CatLib.FusionCategory.FusionMultiplicity.VertexTransport
public import CatLib.FusionCategory.Deformation.AssociatorEquivalence

/-! # Vertex matrices of tensor functors between recoupling models

The matrices act on rows. They include inactive slots so that
matrix products use a common index type.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Recoupling
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C ⥤ D) (G : D ⥤ E) [F.OplaxMonoidal] [G.OplaxMonoidal]
  {X Y Z : C} {X' Y' Z' : D} {X'' Y'' Z'' : E}
  (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (z : F.obj Z ≅ Z')

theorem mapVertex_comp (x' : G.obj X' ≅ X'') (y' : G.obj Y' ≅ Y'') (z' : G.obj Z' ≅ Z'')
    (v : Z ⟶ X ⊗ Y) :
    mapVertex (F ⋙ G) (G.mapIso x ≪≫ x') (G.mapIso y ≪≫ y') (G.mapIso z ≪≫ z') v =
      mapVertex G x' y' z' (mapVertex F x y z v) := by
  simp only [mapVertex,Functor.comp_map,comp_δ,Iso.trans_hom,Iso.trans_inv,Functor.mapIso_hom,
    Functor.mapIso_inv,Functor.map_comp,Category.assoc]
  rw [← δ_natural_assoc,tensorHom_comp_tensorHom]

theorem mapVertex_sum {k : Type*} [Semiring k] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [F.Additive] [F.Linear k] {J : Type*} [Fintype J]
    (a : J → k) (v : J → (Z ⟶ X ⊗ Y)) :
    mapVertex F x y z (∑ i, a i • v i) = ∑ i, a i • mapVertex F x y z (v i) := by
  simp only [mapVertex,Functor.map_sum,Functor.map_smul,Preadditive.sum_comp,
    Preadditive.comp_sum,Linear.smul_comp,Linear.comp_smul]

end Recoupling

namespace FusionMultiplicity.Rules.Recoupling
open CatLib.Recoupling
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M} (P : N.Recoupling k)

/-- A labeling of the images of simple lines and the corresponding
matrices on all trivalent inclusions. -/
def Carries (F : P.Space ⥤ P.Space) [F.Monoidal] (p : I → I)
    (T : I → I → I → Matrix M M k) : Prop :=
  ∃ j : ∀ a, F.obj (P.simpleLine a) ≅ P.simpleLine (p a),
    ∀ a b c i, mapVertex F (j a) (j b) (j c) (P.slotVertex a b c i) =
      ∑ l, T a b c i l • P.slotVertex (p a) (p b) (p c) l

namespace Carries
variable {P} {F G : P.Space ⥤ P.Space} [F.Monoidal] [G.Monoidal]
    {p q : I → I} {T S : I → I → I → Matrix M M k}

theorem comp [G.Additive] [G.Linear k] (f : P.Carries F p T) (g : P.Carries G q S) :
    P.Carries (F ⋙ G) (q ∘ p) (fun a b c => T a b c * S (p a) (p b) (p c)) := by
  obtain ⟨j,hj⟩ := f
  obtain ⟨l,hl⟩ := g
  refine ⟨fun a => G.mapIso (j a) ≪≫ l (p a),?_⟩
  intro a b c i
  rw [mapVertex_comp,hj,mapVertex_sum]
  simp only [hl,Function.comp_apply,Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,smul_smul]
  exact Finset.sum_comm

theorem congr (f : P.Carries F p T) (e : p = q) (v : ∀ a b c, T a b c = S a b c) :
    P.Carries F q S := by
  subst q
  rw [← show T = S from funext fun a => funext fun b => funext fun c => v a b c]
  exact f

end Carries
end FusionMultiplicity.Rules.Recoupling
end CatLib
