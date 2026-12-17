/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:12:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimodulePresentation
public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Semisimple.SupportedHomBasis
public import CatLib.RepresentationTheory.Projective.NormalizeBasis

/-! # Endomorphisms induced by stabilizer elements

Let A be an algebra decomposed into summands indexed by a group such that
multiplication identifies each pair of summands with the product summand.
The endomorphisms of a free module on a simple object have a projective
basis indexed by the stabilizer.
-/

@[expose] public section
noncomputable section
namespace CatLib.LeftActionModules
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] {A : C} [MonObj A] {X : M}
local notation "T" => leftActionMonad M A
local notation "F" => Functor.obj (Monad.free (leftActionMonad M A)) X

/-- Composition of free extensions before using the associator. -/
theorem lift_comp (f g : X ⟶ A ⊙ₗ X) :
    (T).adj.homEquiv X F (((T).adj.homEquiv X F).symm f ≫ ((T).adj.homEquiv X F).symm g) =
      f ≫ A ⊴ₗ g ≫ (αₗ A A X).inv ≫ μ[A] ⊵ₗ X := by
  rw [Adjunction.homEquiv_naturality_right,Equiv.apply_symm_apply]
  rw [Monad.adj,Adjunction.mkOfHomEquiv_homEquiv]
  change f ≫ A ⊴ₗ g ≫ _ = _
  rfl

/-- Composition on lines multiplies the two algebra summands. -/
theorem stabilizer_comp {U V : C} (j : U ⟶ A) (l : V ⟶ A)
    (u : X ⟶ U ⊙ₗ X) (v : X ⟶ V ⊙ₗ X) :
    (T).adj.homEquiv X F (((T).adj.homEquiv X F).symm (u ≫ j ⊵ₗ X) ≫
      ((T).adj.homEquiv X F).symm (v ≫ l ⊵ₗ X)) =
        u ≫ U ⊴ₗ v ≫ (αₗ U V X).inv ≫ ((j ⊗ₘ l) ≫ μ[A]) ⊵ₗ X := by
  have nat := actionAssocIso_inv_naturality j l (𝟙 X)
  simp only [actionHom_id] at nat
  rw [lift_comp,Category.assoc,actionHomRight_comp,Category.assoc,← action_exchange_assoc,
    comp_actionHomLeft,← reassoc_of% nat, actionHom_def]
  simp only [Category.assoc]

variable (k : Type*) [Field k] [IsAlgClosed k] [Preadditive C]
  [Abelian M] [Linear k M] [Simple X] [FiniteDimensional k (X ⟶ X)]
  [(actionLeft M A).Additive] [(actionLeft M A).Linear k]
  [PreservesFiniteColimits (actionLeft M A)]
  [(actionRight C X).Additive]

/-- If a group of lines acts on a simple, the free module has a projective
basis of endomorphisms indexed by the opposite stabilizer group. -/
theorem exists_stabilizer_basis {G : Type*} [Group G] [Fintype G]
    (L : G → C) [∀ g, Simple (L g ⊙ₗ X)]
    (j : ∀ g, L g ⟶ A) (p : ∀ g, A ⟶ L g)
    (diag : ∀ g, j g ≫ p g = 𝟙 _) (off : ∀ g h, g ≠ h → j g ≫ p h = 0)
    (total : ∑ g, p g ≫ j g = 𝟙 A)
    (prod : ∀ g h, ∃ t : L g ⊗ L h ≅ L (g*h), (j g ⊗ₘ j h) ≫ μ[A] = t.hom ≫ j (g*h))
    (S : Subgroup G) (stab : ∀ g, Nonempty (X ≅ L g ⊙ₗ X) ↔ g ∈ S) :
    ∃ β : Sᵐᵒᵖ → Sᵐᵒᵖ → kˣ, Nonempty (ProjectiveEndBasis F β) := by
  let U := actionRight C X
  let i (s : S) := ((stab s.val).mpr s.property).some
  obtain ⟨b,hb⟩ := exists_supportedHomBasis k (fun g => L g ⊙ₗ X)
    (fun g => U.map (j g)) (fun g => U.map (p g))
    (fun g => by rw [← U.map_comp,diag,U.map_id]; rfl)
    (fun g h ne => by rw [← U.map_comp,off g h ne,U.map_zero])
    (by simp only [← U.map_comp,← U.map_sum,total,U.map_id])
    (S : Set G) (fun g => (stab g).mp) i
  let E := LinearAdjunction.homEquiv k (T).adj X F
  let B := (b.map E).reindex (MulOpposite.opEquiv : S ≃ Sᵐᵒᵖ)
  have val (s : Sᵐᵒᵖ) :
      B s = ((T).adj.homEquiv X F).symm ((i s.unop).hom ≫ j s.unop.val ⊵ₗ X) := by
    simp only [B,Module.Basis.reindex_apply,Module.Basis.map_apply,hb]
    rfl
  apply ProjectiveEndBasis.of_basis B
  intro x y
  let a := y.unop.val
  let d := x.unop.val
  obtain ⟨t,ht⟩ := prod a d
  let m : X ≅ L (a*d) ⊙ₗ X := i y.unop ≪≫ (actionLeft M (L a)).mapIso (i x.unop) ≪≫
    (αₗ (L a) (L d) X).symm ≪≫ U.mapIso t
  let n : X ≅ L (a*d) ⊙ₗ X := i (x*y).unop
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k (m.hom ≫ n.inv)
  have nz : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact id_nonzero X (by rw [← (m ≪≫ n.symm).hom_inv_id]; exact (by
      rw [Iso.trans_hom, Iso.symm_hom, ← hc,zero_comp]))
  have hmn : m.hom = c • n.hom := by
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,Category.id_comp]
      using (congrArg (· ≫ n.hom) hc).symm
  refine ⟨Units.mk0 c nz,?_⟩
  apply E.symm.injective
  rw [val,val,val,map_smul]
  change (T).adj.homEquiv X F _ = c • (T).adj.homEquiv X F _
  rw [stabilizer_comp, Equiv.apply_symm_apply]
  rw [ht,comp_actionHomLeft]
  have h := congrArg (· ≫ j (a*d) ⊵ₗ X) hmn
  rw [Linear.smul_comp] at h
  simp only [m,Iso.trans_hom,Category.assoc] at h
  exact h

end CatLib.LeftActionModules
