/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:20:21 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BalancedSchur

/-! # Schur's lemma for automorphisms of a balanced product

Let `T : M ⊠_D N ≃ P` be universal, with `P` invertible. A balanced
endomorphism of the binary functor that respects its left lineator is
already scalar, without assuming right compatibility. In particular a
balanced bimodule automorphism is multiplication by a unit of `k`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8 on automorphisms of the product equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory BalancedGenerators
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] {C D E : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    (T : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier P.carrier)

local notation "pair" => BalancedGenerators.mul (single C D M.carrier) T.outer
local notation "B" => T.tensor.obj

/-- A balanced left-linear endomorphism has the form `s • 𝟙` on every pair. -/
theorem end_scalar (hP : P.HasInverse) (e : (B) ⟶ (B))
    (left : ∀ c m n, (T.outer.leftIso c m n).hom ≫ e.hom.app (c ⊙ₗ m,n) =
      c ⊴ₗ e.hom.app (m,n) ≫ (T.outer.leftIso c m n).hom) :
    ∃ s : k, ∀ m n, e.hom.app (m,n) = s • 𝟙 _ := by
  have dense : (pair).IsDense k := (single_isDense k).mul T M.rightBy
  have nat (i j) (f : (pair).obj i ⟶ (pair).obj j) (hf : (pair).arrow i j f) :
      f ≫ e.hom.app j = e.hom.app i ≫ f := by
    cases hf with
    | first m m' f _ n => exact e.hom.naturality (f ×ₘ 𝟙 n)
    | second m f => exact e.hom.naturality (𝟙 m ×ₘ f)
    | balance m d n =>
      have eq : ((single C D M.carrier).shift (B) m d n).hom =
          ((B).balance m d n).hom := by
        change ((B).first n).map (𝟙 _) ≫ _ = _
        erw [((B).first n).map_id, Category.id_comp]
        rfl
      erw [eq]
      exact e.comm m d n
  have act (c : C) (i) :
      ((pair).leftIso c i).hom ≫ e.hom.app ((pair).left c i) =
        c ⊴ₗ e.hom.app i ≫ ((pair).leftIso c i).hom := by
    obtain ⟨m,n⟩ := i
    have eq : ((pair).leftIso c (m,n)).hom = (T.outer.leftIso c m n).hom := by
      change _ ≫ ((B).first n).map (𝟙 _) = _
      erw [((B).first n).map_id, Category.comp_id]
      rfl
    rw [eq]
    exact left c m n
  obtain ⟨s,hs⟩ := dense.end_scalar hP e.hom.app nat act
  exact ⟨s,fun m n => hs (m,n)⟩

/-- A balanced natural automorphism commuting with the outer left action
is scalar even on nonsimple pairs, with the same unit `s : kˣ`. -/
theorem aut_scalar (hP : P.HasInverse) (e : (B) ≅ (B))
    (left : ∀ c m n, (T.outer.leftIso c m n).hom ≫ e.hom.hom.app (c ⊙ₗ m,n) =
      c ⊴ₗ e.hom.hom.app (m,n) ≫ (T.outer.leftIso c m n).hom) :
    ∃ s : kˣ, ∀ m n, e.hom.hom.app (m,n) = s • 𝟙 _ := by
  obtain ⟨s,hs⟩ := T.end_scalar hP e.hom left
  by_cases h : s = 0
  · refine ⟨1,fun m n => ?_⟩
    have z := hs m n
    rw [h, zero_smul] at z
    have t : e.hom.hom.app (m,n) ≫ e.inv.hom.app (m,n) = 𝟙 _ :=
      (BalancedBifunctor.forget.mapIso e).hom_inv_id_app (m,n)
    rw [z, Limits.zero_comp] at t
    rw [z, one_smul, t]
  exact ⟨Units.mk0 s h,hs⟩

end CatLib.BimoduleTensorProduct
