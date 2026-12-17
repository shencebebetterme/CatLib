/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:23:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineBlocks
public import CatLib.FusionCategory.Frobenius.GaugeFibers
public import CatLib.FusionCategory.Finiteness.Braidings

/-! # Braiding coordinates have finite stabilizer orbit

Transport the actual braiding by the basis-change tensorator. On
homogeneous lines this gives the matrix action, including all higher
multiplicities. Finiteness of the braidings of a fixed fusion category
then applies.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory FusionChannels FusionMultiplicity FusionMultiplicity.Rules Matrix Slots
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) {k R : Type} [Field k] [CommRing R]

open MonoidalCategory VertexGauge

def entries (f : ∀ a b : I, pair N k a b ⟶ pair N k b a) : Index I M → k
  | (a,b,c,i,j) => coord N b a c j (component (f a b) c (gen N a b c i))

theorem entries_change (u : N.VertexGauge k) (f : ∀ a b : I, pair N k a b ⟶ pair N k b a) :
    entries N (fun a b => tensorator u (GradedVec.line k a) (GradedVec.line k b) ≫
      f a b ≫ tensorator u⁻¹ (GradedVec.line k b) (GradedVec.line k a)) =
    (data N).act u (entries N f) := by
  funext ⟨a,b,c,i,j⟩
  change coord N b a c j (component _ c (gen N a b c i)) =
    ((N.vertexAction k a b c u).val * block (entries N f) a b c *
      (N.vertexAction k b a c u).inv) i j
  rw [mul_assoc]
  simp only [component_comp,tensorator_gen,coord_tensorator,map_sum,map_smul,
    smul_eq_mul,Matrix.mul_apply,block,Matrix.of_apply,entries,map_inv]
  rfl

variable {N}

def braid (A : N.Recoupling k) (B : BraidedCategory A.Space) : Index I M → k :=
  entries N fun a b => (B.braiding (GradedVec.line k a) (GradedVec.line k b)).hom

theorem pull (A D : N.Recoupling k) (u : N.VertexGauge k)
    (h : u • A = D) (B : BraidedCategory D.Space) :
    ∃ B' : BraidedCategory A.Space, braid A B' = (data N).act u⁻¹ (braid D B) := by
  subst D
  let F := (equivalence u A).functor
  let β : ∀ X Y : A.Space, X ⊗ Y ≅ Y ⊗ X := fun X Y =>
    (tensorIso u X Y).symm ≪≫ B.braiding X Y ≪≫ tensorIso u Y X
  let B' := BraidedCategory.ofFaithful F β (by
    intro X Y
    change (tensorIso u X Y).hom ≫ (tensorIso u X Y).inv ≫
      (B.braiding X Y).hom ≫ (tensorIso u Y X).hom =
      (B.braiding X Y).hom ≫ (tensorIso u Y X).hom
    rw [Iso.hom_inv_id_assoc])
  refine ⟨B',?_⟩
  unfold braid
  rw [← entries_change, inv_inv]
  rfl

theorem finite [IsAlgClosed k] [CharZero k] (A : N.RigidForm k) (B : BraidedCategory A.Space) :
    (data N).FiniteChoices A.data (braid A.data B) := by
  let := A.fusion
  let := CatLib.finite_braidings k A.Space
  apply (Set.finite_range (braid A.data)).subset
  rintro _ ⟨u,hu,rfl⟩
  have he : u⁻¹ • A.data = A.data := inv_smul_eq_iff.mpr hu.symm
  obtain ⟨B',h⟩ := pull A.data A.data u⁻¹ he B
  rw [inv_inv] at h
  exact ⟨B',h⟩

end CatLib.Frobenius.BraidCoordinates
