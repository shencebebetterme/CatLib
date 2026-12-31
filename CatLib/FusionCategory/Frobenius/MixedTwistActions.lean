/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:00:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UniformTwistPlace
public import CatLib.FusionCategory.Frobenius.SimpleSplitting

/-! # Mixed word actions on multiplicity spaces -/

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

open Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts

omit [BraidedCategory C] in
def post {G : Type} [Group G] (f : G →* End X) (S : C) : Representation ℂ G (S ⟶ X) where
  toFun g := Linear.rightComp ℂ S (f g).asHom
  map_one' := by
    rw [map_one,End.one_asHom]
    exact LinearMap.ext fun v => Category.comp_id v
  map_mul' g h := by
    rw [map_mul,End.mul_asHom]
    exact LinearMap.ext fun v => (Category.assoc v _ _).symm

def mixed (A B D S : C) := post (letters A B D) S

variable (C) in
def MixedSplitting : Prop :=
  ∀ (A B D S : C) [Simple A] [Simple B] [Simple D] [Simple S],
    (mixed A B D S).IsSemisimpleRepresentation

/-- The three inputs may independently land in any simple summand of the
repeated color. The free generators preserve these subspaces. -/
theorem repeated (h : MixedSplitting C) (X S : C) [Simple S] :
    (mixed X X X S).IsSemisimpleRepresentation := by
  obtain ⟨n,s,⟨e⟩⟩ := exists_rep_decomposition ℂ X
  let W (i : Fin n) := (s i).rep
  let i (j) := biproduct.ι W j ≫ e.inv
  let p (j) := e.hom ≫ biproduct.π W j
  have t : ∑ j, p j ≫ i j = 𝟙 X := by
    simp only [i,p,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp,biproduct.total]
    simp
  let src (u : Fin n × Fin n × Fin n) := (i u.1 ⊗ₘ i u.2.1) ⊗ₘ i u.2.2
  let dst (u : Fin n × Fin n × Fin n) := (p u.1 ⊗ₘ p u.2.1) ⊗ₘ p u.2.2
  have ht : ∑ u, dst u ≫ src u = 𝟙 _ := by
    simp only [src,dst,Fintype.sum_prod_type,tensorHom_comp_tensorHom,
      ← tensor_sum,← sum_tensor,t,id_tensorHom_id]
  refine Disk.Slots.by_images
    (fun u : Fin n × Fin n × Fin n => S ⟶ ((W u.1 ⊗ W u.2.1) ⊗ W u.2.2))
    _ (fun u => mixed (W u.1) (W u.2.1) (W u.2.2) S)
    (fun u => Linear.rightComp ℂ S (src u)) ?_ ?_ (fun u => h _ _ _ _)
  · intro u g v
    change (v ≫ (letters _ _ _ g).asHom) ≫ src u =
      (v ≫ src u) ≫ (letters X X X g).asHom
    rw [Category.assoc,Category.assoc,natural_letters]
  intro v
  refine ⟨fun u => v ≫ dst u,?_⟩
  change ∑ u, (v ≫ dst u) ≫ src u = v
  simp_rw [Category.assoc]
  rw [← Preadditive.comp_sum,ht,Category.comp_id]

end Cable


end CatLib.Frobenius.Growth
