/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.FusionCategory.LocalModuleTrace
public import CatLib.TensorCategory.Bimodule.Regular
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Pivotal.Ribbon

/-! # The twist trace on nonlocal simple modules

The twist exchanges the two induced left actions. Averaging over the right
action preserves this relation and the trace, so a nonzero trace forces the
two actions on a simple module to coincide.
-/

@[expose] public section
noncomputable section

namespace CatLib.RightModules
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
open TensorCategory.Bimod FusionCenter

set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- The twist intertwines the negative left action with the positive one.
Averaging over the right action preserves this intertwining relation. -/
theorem twist_rightAverage_intertwines [IsCommMonObj A] (t : BraidingTwist C)
    (ht : t.θ.hom.app A = 𝟙 A) (s : A ⟶ A ⊗ A) (M : RightModules A) :
    ((β_ M.A A).inv ≫ M.a) ≫ rightAverage s M.a M.a (t.θ.hom.app M.A) =
      A ◁ rightAverage s M.a M.a (t.θ.hom.app M.A) ≫ (β_ A M.A).hom ≫ M.a := by
  refine comp_rightAverage_of_middle s _ M.a ((β_ A M.A).hom ≫ M.a) M.a ?_
    M.action.braidedLeftAction_middle _ ?_
  · exact @RightModuleObject.braidedLeftAction_middle C _ _ (reverseBraiding C)
      A _ _ M.action (commutative_reverse A)
  · have eq := t.θ.hom.naturality M.a
    change M.a ≫ t.θ.hom.app M.A = t.θ.hom.app (M.A ⊗ A) ≫ M.a at eq
    rw [Category.assoc, eq, t.tensor.app_tensor, ht, tensorHom_id, Category.assoc,
      Iso.inv_hom_id_assoc, braiding_naturality_right_assoc, Category.assoc]

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
  (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
  (r : RibbonStructure C) (hn : ribbonTrace k r A (𝟙 A) ≠ 0)

include h hn in
/-- Averaging an endomorphism of a module carrier over a bimodule section
of multiplication preserves its ambient ribbon trace. -/
theorem ribbonTrace_rightAverage (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (split : s ≫ μ[A] = 𝟙 A) (M : RightModules A) (f : M.A ⟶ M.A) :
    ribbonTrace k r M.A (rightAverage s M.a M.a f) = ribbonTrace k r M.A f := by
  let _ := TensorCategory.twistedPairing r.θ A
  have ne : η[A] ≠ 0 := by
    intro z
    have hz : 𝟙 A = 0 := by
      rw [← cancel_epi (λ_ A).hom, ← MonObj.one_mul, z]
      simp
    exact hn (by rw [hz, map_zero])
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] ne).mp h.2
    (Pivotal.rightPartialTrace A (Aᘁ : C) ((λ_ A).hom ≫ s))
  have tr (N : RightModules A) (a : N.A ⟶ N.A) :
      ribbonTrace k r N.A (rightAverage s N.a N.a a) = c * ribbonTrace k r N.A a := by
    have hg : N.a ≫ rightSection s N.a = (ρ_ N.A).inv ▷ A ≫
        ((α_ N.A (𝟙_ C) A).hom ≫ N.A ◁ ((λ_ A).hom ≫ s) ≫ (α_ N.A A A).inv) ≫ N.a ▷ A := by
      rw [comp_rightSection s hs.1.symm N.a N.action.assoc]
      monoidal
    have hp : Pivotal.rightPartialTrace A (Aᘁ : C) (N.a ≫ rightSection s N.a) = c • 𝟙 N.A := by
      rw [hg, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
        Pivotal.rightPartialTrace_whiskerLeft, ← hc, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, show N.A ◁ η[A] ≫ N.a = _ from N.action.unit, Linear.comp_smul,
        Iso.inv_hom_id]
    rw [← smul_eq_mul, ← map_smul]
    apply congrArg (fun t => (TensorCategory.unitEndEquiv C k).symm (End.of t))
    change TensorCategory.ribbonTrace r.θ (rightAverage s N.a N.a a) =
      TensorCategory.ribbonTrace r.θ (c • a)
    rw [rightAverage, TensorCategory.ribbonTrace_comm, Category.assoc,
      TensorCategory.ribbonTrace_eq_ribbonTrace_rightPartialTrace r.tensor,
      Pivotal.rightPartialTrace_comp_left, hp, Linear.comp_smul, Category.comp_id]
  have hc1 : c = 1 := by
    let N := regular A
    have eq := tr N (𝟙 N.A)
    rw [rightAverage_eq_self s split N.a N.a N.action.unit N.action.assoc (𝟙 N.A) (by simp)] at eq
    apply mul_right_cancel₀ hn
    rw [_root_.one_mul]
    exact eq.symm
  rw [tr, hc1, _root_.one_mul]

include h in
/-- On a nonlocal simple module the averaged twist vanishes. Otherwise it
would be an isomorphism intertwining both left actions with the same one. -/
theorem rightAverage_twist_eq_zero_of_not_local (ht : r.θ.hom.app A = 𝟙 A)
    (s : A ⟶ A ⊗ A) (hs : IsBimoduleComultiplication s)
    (M : RightModules A) [Simple M] (hloc : ¬ IsLocalModule A M) :
    rightAverage s M.a M.a (r.θ.hom.app M.A) = 0 := by
  let _ := h.1.1
  let q : M ⟶ M := ⟨rightAverage s M.a M.a (r.θ.hom.app M.A),
    (comp_rightAverage s hs.1.symm hs.2.symm M.a M.a M.action.assoc M.action.assoc _).symm⟩
  change q.f = 0
  by_contra nz
  have hq : q ≠ 0 := fun z => nz (by rw [z]; rfl)
  let _ := isIso_of_hom_simple hq
  let _ : IsIso q.f := (Monad.forget (rightModuleMonad A)).map_isIso q
  apply hloc
  apply (isLocalModule_iff M).mpr
  apply (cancel_mono q.f).mp
  refine Eq.trans ?_ (twist_rightAverage_intertwines r.toBraidingTwist ht s M).symm
  change ((β_ A M.A).hom ≫ M.a) ≫ q.f = A ◁ q.f ≫ (β_ A M.A).hom ≫ M.a
  rw [Category.assoc, braiding_naturality_right_assoc, hom_comm A q]

/-- The positive twist has trace zero on every nonlocal simple module. -/
theorem ribbonTrace_twist_eq_zero_of_not_local
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A) (r : RibbonStructure C)
    (ht : r.θ.hom.app A = 𝟙 A) (hn : ribbonTrace k r A (𝟙 A) ≠ 0)
    (M : RightModules A) [Simple M] (hloc : ¬ IsLocalModule A M) :
    ribbonTrace k r M.A (r.θ.hom.app M.A) = 0 := by
  obtain ⟨s, hs, split⟩ := h.1.2
  rw [← ribbonTrace_rightAverage k A h r hn s hs split M,
    rightAverage_twist_eq_zero_of_not_local k A h r ht s hs M hloc, map_zero]

end CatLib.RightModules
