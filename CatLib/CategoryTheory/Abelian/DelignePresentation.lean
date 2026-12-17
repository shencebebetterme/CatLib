/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:45:02 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneSimple

/-! # Presenting objects of a Deligne product by exterior pairs

Every finite-length object is a quotient of one exterior product.
For a simple quotient, choose an exterior map with nonzero composite.
Enlarge the exterior product of the preceding term of a composition
series by adding the two factors separately.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped CategoryTheory.Prod ZeroObject
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
universe v l

namespace DeligneTensorProduct
variable {k : Type l} [Field k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)

local notation "J" => T.tensor.obj

private theorem map_zero_pair {P X : C} {Q Y : D} :
    (J).map ((0 : P ⟶ X) ×ₘ (0 : Q ⟶ Y)) = 0 := by
  rw [← T.exteriorHomEquiv_tmul, TensorProduct.zero_tmul, map_zero]

/-- Two exterior maps factor simultaneously through a single exterior map. -/
theorem joint_exterior_factor {P X : C} {Q Y : D} {Z : E}
    (f : (J).obj (P,Q) ⟶ Z) (g : (J).obj (X,Y) ⟶ Z) :
    ∃ a : (J).obj (P ⊞ X,Q ⊞ Y) ⟶ Z,
      (J).map (biprod.inl ×ₘ biprod.inl) ≫ a = f ∧ (J).map (biprod.inr ×ₘ biprod.inr) ≫ a = g := by
  refine ⟨(J).map (biprod.fst ×ₘ biprod.fst) ≫ f + (J).map (biprod.snd ×ₘ biprod.snd) ≫ g, ?_, ?_⟩
  all_goals
    simp only [Preadditive.comp_add, ← Category.assoc, ← Functor.map_comp]
    simp [T.map_zero_pair]
  · change (J).map (𝟙 (P,Q)) ≫ f = f
    rw [(J).map_id, Category.id_comp]
  · change (J).map (𝟙 (X,Y)) ≫ g = g
    rw [(J).map_id, Category.id_comp]

/-- A finite-length object is an epimorphic image of a single exterior pair. -/
theorem exists_epi_from_exterior {Z : E} (finite : HasFiniteLength Z) :
    ∃ (x : C × D) (p : (J).obj x ⟶ Z), Epi p := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero h => exact ⟨(0,0), 0, ⟨fun _ _ _ => h.eq_of_src _ _⟩⟩
  | snoc S hs simple prev ih =>
    obtain ⟨⟨P,Q⟩,p,epi⟩ := ih
    have := hs.epi_g
    obtain ⟨X,Y,g,ng⟩ : ∃ (X : C) (Y : D) (g : (J).obj (X,Y) ⟶ S.X₂), g ≫ S.g ≠ 0 := by
      by_contra! h
      have zero : S.g = 0 := T.exterior_hom_ext S.g 0 (fun X Y g => by rw [h,comp_zero])
      exact id_nonzero S.X₃ ((cancel_epi S.g).mp (by simp [zero]))
    have := epi_of_nonzero_to_simple ng
    obtain ⟨a,ha,hb⟩ := T.joint_exterior_factor (p ≫ S.f) g
    refine ⟨_,a,Preadditive.epi_iff_cancel_zero _ |>.mpr ?_⟩
    intro W b zb
    have h₁ : S.f ≫ b = 0 := by
      apply (cancel_epi p).mp
      rw [← Category.assoc, ← ha, Category.assoc, zb, comp_zero, comp_zero]
    obtain ⟨d,hd⟩ := CokernelCofork.IsColimit.desc' hs.gIsCokernel b h₁
    change S.g ≫ d = b at hd
    have z : d = 0 := by
      apply (cancel_epi (g ≫ S.g)).mp
      rw [Category.assoc, hd, ← hb, Category.assoc, zb, comp_zero, comp_zero]
    rw [← hd, z, comp_zero]

/-- In a locally finite product every object has a two-term presentation
by exterior objects, with no projectivity or splitting assumption. -/
theorem exists_exterior_presentation [LocallyFinite k E] (Z : E) :
    ∃ (x y : C × D) (f : (J).obj x ⟶ (J).obj y) (p : (J).obj y ⟶ Z)
      (_ : Epi p) (h : f ≫ p = 0), Nonempty (IsColimit (CokernelCofork.ofπ p h)) := by
  obtain ⟨y,p,ep⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) Z)
  obtain ⟨x,q,eq⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) (kernel p))
  let S := ShortComplex.mk (q ≫ kernel.ι p) p (by simp)
  have ex : S.Exact := by
    apply S.exact_iff_epi_kernel_lift.mpr
    change Epi (kernel.lift p (q ≫ kernel.ι p) _)
    rw [show kernel.lift p (q ≫ kernel.ι p) _ = q from (cancel_mono (kernel.ι p)).mp (by simp)]
    exact eq
  let : Epi S.g := ep
  exact ⟨x,y,S.f,p,ep,S.zero,⟨ex.gIsCokernel⟩⟩

end DeligneTensorProduct
end CatLib
