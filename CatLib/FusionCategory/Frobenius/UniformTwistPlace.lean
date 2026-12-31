/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:45:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjacentTwistWords
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # A single coefficient place for arbitrary triples of labels -/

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
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

omit [BraidedCategory C] in
def Dominates (X : C) : Prop := ∀ A : C, ∀ [Simple A], Nonempty (Retract A X)

omit [BraidedCategory C] in
theorem dominating (C : Type*) [Category.{0} C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] : ∃ X : C, Dominates X := by
  let v := SimpleClass.rep (C := C)
  refine ⟨⨁ v,fun A _ => ?_⟩
  let e := SimpleClass.repOfIso A
  exact ⟨⟨e.inv ≫ biproduct.ι v _,biproduct.π v _ ≫ e.hom,by simp⟩⟩

omit [BraidedCategory C] in
theorem Dominates.frame (h : Dominates X) (A : C) :
    ∃ (n : ℕ) (i : Fin n → (A ⟶ X)) (p : Fin n → (X ⟶ A)), ∑ j, i j ≫ p j = 𝟙 A := by
  obtain ⟨n,s,⟨e⟩⟩ := exists_rep_decomposition ℂ A
  let W (i : Fin n) := (s i).rep
  let r (i : Fin n) := (h (W i)).some
  refine ⟨n,fun i => e.hom ≫ biproduct.π W i ≫ (r i).i,
    fun i => (r i).r ≫ biproduct.ι W i ≫ e.inv,?_⟩
  simp only [Category.assoc,Retract.retract_assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc (biproduct.π W _)]
  rw [← Preadditive.sum_comp,biproduct.total]
  simp

theorem all_bounded (h : Dominates X) (c : PlaceBounded κ.toRingHom (letters X X X))
    (A B D : C) : PlaceBounded κ.toRingHom (letters A B D) := by
  obtain ⟨m,i,p,u⟩ := h.frame A
  obtain ⟨n,j,q,v⟩ := h.frame B
  obtain ⟨k,l,r,w⟩ := h.frame D
  let src (s : Fin m × Fin n × Fin k) := (i s.1 ⊗ₘ j s.2.1) ⊗ₘ l s.2.2
  let dst (s : Fin m × Fin n × Fin k) := (p s.1 ⊗ₘ q s.2.1) ⊗ₘ r s.2.2
  have t : ∑ s, src s ≫ dst s = 𝟙 _ := by
    simp only [src,dst,Fintype.sum_prod_type,tensorHom_comp_tensorHom,
      ← tensor_sum,← sum_tensor,u,v,w,id_tensorHom_id]
  let T : End ((X ⊗ X) ⊗ X) →ₗ[ℂ] End ((A ⊗ B) ⊗ D) :=
    End.linearEquiv.symm.toLinearMap.comp ((∑ s,
      (Linear.leftComp ℂ _ (src s)).comp (Linear.rightComp ℂ _ (dst s))).comp
        End.linearEquiv.toLinearMap)
  have e (g : FreeGroup (Fin 2)) : T (letters X X X g) = letters A B D g := by
    apply End.ext
    change (∑ s, (Linear.leftComp ℂ _ (src s)).comp (Linear.rightComp ℂ _ (dst s)))
      (letters X X X g).asHom = _
    rw [LinearMap.sum_apply]
    change ∑ s, src s ≫ (letters X X X g).asHom ≫ dst s = _
    have a (s) : src s ≫ (letters X X X g).asHom = (letters A B D g).asHom ≫ src s :=
      (natural_letters _ _ _ _).symm
    simp_rw [← Category.assoc,a,Category.assoc]
    rw [← Preadditive.comp_sum,t,Category.comp_id]
  simpa only [e] using c.map T

end Cable


end CatLib.Frobenius.Growth
