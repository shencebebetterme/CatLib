/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:29:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredFrames
public import CatLib.FusionCategory.Frobenius.ThreeStrandWeights

/-! # Multiplicity actions with arbitrary labels and exterior factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Limits Disk.Slots FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts

theorem mixed_retract (e : Retract A X) (d : Retract B X) (p : Retract D X)
    (S : C) (ss : (mixed X X X S).IsSemisimpleRepresentation) :
    (mixed A B D S).IsSemisimpleRepresentation := by
  let i := (e.i ⊗ₘ d.i) ⊗ₘ p.i
  let j := (e.r ⊗ₘ d.r) ⊗ₘ p.r
  have m : i ≫ j = 𝟙 _ := by
    simp only [i,j,tensorHom_comp_tensorHom,Retract.retract,id_tensorHom_id]
  refine by_embedding _ _ (Linear.rightComp ℂ S i) ?_ ?_ ss
  · apply Function.LeftInverse.injective (g := fun v => v ≫ j)
    intro v
    change (v ≫ i) ≫ j = v
    rw [Category.assoc,m,Category.comp_id]
  intro g v
  change (v ≫ (letters _ _ _ g).asHom) ≫ i = (v ≫ i) ≫ (letters X X X g).asHom
  rw [Category.assoc,Category.assoc,natural_letters]

theorem MixedSplitting.all (h : MixedSplitting C) (A B D S : C) [Simple S] :
    (mixed A B D S).IsSemisimpleRepresentation := by
  let v : Fin 3 → C := ![A,B,D]
  let e (i : Fin 3) : Retract (v i) (⨁ v) :=
    ⟨biproduct.ι v i,biproduct.π v i,by simp⟩
  exact mixed_retract (e 0) (e 1) (e 2) S (repeated h (⨁ v) S)

omit [BraidedCategory C] in
/-- Every vector is a sum of composites through the images of simple
objects. On the final arrow the given action is the multiplicity action. -/
theorem post_map {G : Type} [Group G] (μ : G →* End X)
    (ss : ∀ (S : C) [Simple S], (post μ S).IsSemisimpleRepresentation)
    (H : C ⥤ C) [H.Additive] [H.Linear ℂ] (Y : C) :
    (post ((H.mapEnd X).comp μ) Y).IsSemisimpleRepresentation := by
  obtain ⟨n,s,⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let W (i : Fin n) := (s i).rep
  let a i := biproduct.ι W i ≫ e.inv
  let b i := e.hom ≫ biproduct.π W i
  have k : ∑ i, b i ≫ a i = 𝟙 X := by
    simp only [a,b,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  let T := Module.finBasis ℂ (Y ⟶ H.obj X)
  let J := Fin (Module.finrank ℂ (Y ⟶ H.obj X)) × Fin n
  let L (j : J) : (W j.2 ⟶ X) →ₗ[ℂ] (Y ⟶ H.obj X) :=
    (Linear.leftComp ℂ _ (T j.1 ≫ H.map (b j.2))).comp (H.mapLinearMap ℂ)
  refine by_images (fun j : J => W j.2 ⟶ X) _
    (fun j => post μ (W j.2)) L ?_ ?_ (fun j => ss _)
  · intro j g v
    change (T j.1 ≫ H.map (b j.2)) ≫ H.map (v ≫ (μ g).asHom) =
      ((T j.1 ≫ H.map (b j.2)) ≫ H.map v) ≫ H.map (μ g).asHom
    rw [H.map_comp v,Category.assoc (T j.1 ≫ H.map (b j.2))]
  intro v
  refine ⟨fun j => T.repr v j.1 • a j.2,?_⟩
  change ∑ j : J, (T j.1 ≫ H.map (b j.2)) ≫ H.map (T.repr v j.1 • a j.2) = _
  simp only [J,Fintype.sum_prod_type,H.map_smul,Linear.comp_smul,Category.assoc,
    ← H.map_comp,← Finset.smul_sum,← Preadditive.comp_sum,← H.map_sum,k,H.map_id,Category.comp_id]
  exact T.sum_repr v

theorem exterior (h : MixedSplitting C) (A B D U W : C) :
    (post (((tensorLeft U ⋙ tensorRight W).mapEnd _).comp (letters A B D))
      (𝟙_ C)).IsSemisimpleRepresentation :=
  post_map (letters A B D) (h.all A B D) _ _
end Cable


end CatLib.Frobenius.Growth
